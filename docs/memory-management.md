# BYTEIX-BASIC Memory Management Style
* The way BYTEIX-BASIC handles Memory Management is called "The Cage".
* The Cage is a way of managing memory either automatically without limiting low-level abilities, or you can just manage it manually if you'd like to do that.
* The Cage works by taking memory, and putting it inside an 8 bit, 16 bit, 32 bit, or 64 bit cell.
* The Cage (by default) will take this memory and manage it automatically, but you can still modify the cell, or raw memory addresses.
* Or if you'd like to, you can take said memory, and put it in a subcage. Subcage are cages capable of holding any sort of bc (bit cell), but you manage the memory all by yourself.
* You can put all of your memory in a subcage and manage it yourself, get tired of that and move it back to a normal cage, or put the less important memory and put it in a normal cage
* and put all the much more important memory in a subcage for you to manage yourself.
* Demonstration of Cage-style memory management can be found in BYTEIX-BASIC/2BC/Computational-Residue.
