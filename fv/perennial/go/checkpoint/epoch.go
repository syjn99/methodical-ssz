package checkpoint

import (
	"encoding/binary"

	ssz "github.com/OffchainLabs/methodical-ssz/ssz"
)

// Epoch is a stand-in for the Prysm type primitives.Epoch.
// It has the decoder and encoder of an SSZ uint64.
type Epoch uint64

func (e Epoch) MarshalSSZTo(dst []byte) ([]byte, error) {
	return binary.LittleEndian.AppendUint64(dst, uint64(e)), nil
}

func (e *Epoch) UnmarshalSSZ(buf []byte) error {
	if len(buf) != 8 {
		return ssz.ErrSize
	}
	*e = Epoch(binary.LittleEndian.Uint64(buf))
	return nil
}

// Checkpoint has the SSZ fields of the Prysm type v1alpha1.Checkpoint.
type Checkpoint struct {
	Epoch Epoch
	Root  []byte
}
