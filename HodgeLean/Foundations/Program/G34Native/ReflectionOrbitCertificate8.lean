module

public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate7

@[expose] public section

/-! # Integer reflection certificate 9 -/
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
namespace HodgeLean.Foundations.Program.G34Native

/-- Indices of the images under printed reflection 9.
Source: G34 v1.5, Appendix A, reflection formula; verified by the integer identity below. -/
def reflectionOrbitTransitionBlocks8 : Array (Array Nat) := #[
  #[0, 13, 17, 3, 27, 5, 6, 41, 44, 49, 54, 11, 61, 1, 73, 79, 84, 2, 93, 98, 102, 21, 22, 116, 121, 126, 130],
  #[4, 137, 139, 30, 145, 32, 152, 157, 35, 165, 170, 109, 39, 180, 7, 42, 190, 8, 45, 199, 203, 209, 9, 50, 51, 52, 229],
  #[10, 55, 240, 57, 247, 59, 253, 12, 62, 117, 64, 131, 181, 67, 272, 279, 70, 160, 285, 14, 74, 164, 294, 297, 107, 15, 80],
  #[310, 112, 317, 16, 85, 86, 154, 88, 319, 269, 248, 333, 18, 94, 95, 341, 343, 19, 351, 356, 268, 20, 363, 368, 208, 370, 78],
  #[373, 38, 379, 111, 82, 113, 114, 390, 23, 63, 395, 398, 234, 24, 401, 123, 407, 408, 25, 127, 128, 129, 26, 65, 132, 417, 419],
  #[422, 136, 28, 404, 29, 431, 328, 142, 437, 439, 31, 446, 147, 453, 433, 150, 459, 33, 153, 87, 155, 250, 34, 158, 311, 71, 469],
  #[162, 471, 75, 36, 166, 225, 480, 375, 37, 171, 483, 463, 174, 175, 176, 177, 178, 493, 40, 66, 182, 399, 184, 502, 504, 506, 507],
  #[509, 43, 516, 192, 321, 194, 337, 196, 197, 427, 46, 200, 201, 426, 47, 204, 205, 206, 207, 105, 48, 293, 522, 212, 278, 214, 544],
  #[545, 217, 541, 219, 220, 221, 222, 223, 554, 167, 358, 227, 556, 53, 271, 231, 232, 308, 120, 235, 324, 301, 238, 239, 56, 241, 566],
  #[243, 244, 568, 428, 58, 91, 499, 156, 251, 340, 60, 530, 329, 393, 257, 258, 259, 260, 335, 262, 263, 264, 413, 266, 267, 101, 90],
  #[270, 230, 68, 593, 409, 275, 276, 277, 213, 69, 280, 481, 465, 467, 572, 72, 286, 574, 288, 604, 436, 291, 292, 210, 76, 295, 611],
  #[77, 298, 460, 300, 237, 612, 303, 621, 454, 306, 561, 233, 418, 81, 159, 312, 347, 314, 315, 316, 83, 318, 89, 320, 193, 334, 323],
  #[236, 325, 575, 369, 141, 255, 548, 331, 607, 92, 322, 261, 336, 195, 476, 448, 252, 96, 618, 97, 344, 345, 391, 313, 348, 349, 479],
  #[99, 352, 353, 550, 643, 100, 357, 226, 359, 415, 551, 486, 103, 364, 651, 366, 652, 104, 327, 106, 655, 372, 108, 475, 169, 376, 377],
  #[443, 110, 402, 563, 560, 383, 384, 385, 642, 387, 388, 627, 115, 346, 576, 256, 394, 118, 396, 397, 119, 183, 414, 122, 380, 594, 138],
  #[405, 406, 124, 125, 274, 597, 497, 462, 265, 400, 360, 416, 133, 309, 134, 420, 681, 135, 434, 424, 440, 202, 198, 246, 672, 546, 140],
  #[617, 149, 423, 629, 290, 143, 438, 144, 425, 441, 442, 378, 444, 534, 146, 447, 339, 449, 514, 705, 693, 148, 305, 698, 456, 457, 458],
  #[151, 299, 461, 412, 173, 585, 282, 588, 283, 468, 161, 470, 163, 472, 473, 474, 374, 338, 485, 478, 350, 168, 281, 532, 172, 659, 477],
  #[362, 547, 719, 491, 633, 489, 492, 179, 494, 495, 539, 411, 498, 249, 623, 650, 185, 524, 186, 724, 187, 188, 508, 189, 510, 721, 662],
  #[708, 450, 728, 191, 517, 518, 519, 520, 521, 211, 523, 503, 525, 690, 565, 528, 577, 254, 531, 482, 533, 445, 535, 536, 537, 538, 496],
  #[731, 218, 707, 543, 215, 216, 430, 487, 330, 549, 354, 361, 552, 553, 224, 555, 228, 557, 580, 559, 382, 307, 562, 381, 564, 527, 242],
  #[567, 245, 734, 632, 571, 284, 573, 287, 326, 392, 529, 578, 666, 558, 581, 582, 583, 584, 464, 586, 587, 466, 599, 590, 591, 678, 273],
  #[403, 631, 596, 410, 598, 589, 625, 601, 691, 736, 289, 605, 606, 332, 608, 609, 696, 296, 302, 685, 614, 615, 616, 432, 342, 619, 620],
  #[304, 657, 500, 624, 600, 628, 389, 626, 435, 630, 595, 570, 490, 665, 663, 636, 637, 638, 639, 640, 641, 386, 355, 644, 645, 646, 647],
  #[648, 649, 501, 365, 367, 653, 654, 371, 661, 622, 658, 484, 660, 656, 512, 635, 717, 634, 579, 667, 668, 732, 673, 671, 429, 670, 694],
  #[675, 676, 677, 592, 679, 750, 421, 682, 683, 684, 613, 686, 687, 688, 689, 526, 602, 703, 452, 674, 697, 610, 695, 455, 742, 726, 701],
  #[702, 692, 706, 451, 704, 542, 513, 709, 710, 711, 712, 714, 713, 715, 716, 664, 718, 488, 720, 511, 730, 727, 505, 754, 700, 723, 515],
  #[729, 722, 540, 669, 733, 569, 735, 603, 737, 745, 739, 740, 741, 699, 743, 744, 738, 746, 747, 748, 749, 680, 751, 752, 753, 725, 755]
 ]

/-- Bounded lookup of the image index.
Source: the explicit integer reflection certificate below. -/
def reflectionOrbitTransition8 (j : Nat) : Nat :=
  (reflectionOrbitTransitionBlocks8[j / 27]!)[j % 27]!

/-- Integer identities for orbit entries 0 through 20.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_0 :
    (List.range' 0 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 21 through 41.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_1 :
    (List.range' 21 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 42 through 62.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_2 :
    (List.range' 42 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 63 through 83.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_3 :
    (List.range' 63 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 84 through 104.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_4 :
    (List.range' 84 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 105 through 125.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_5 :
    (List.range' 105 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 126 through 146.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_6 :
    (List.range' 126 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 147 through 167.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_7 :
    (List.range' 147 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 168 through 188.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_8 :
    (List.range' 168 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 189 through 209.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_9 :
    (List.range' 189 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 210 through 230.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_10 :
    (List.range' 210 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 231 through 251.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_11 :
    (List.range' 231 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 252 through 272.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_12 :
    (List.range' 252 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 273 through 293.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_13 :
    (List.range' 273 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 294 through 314.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_14 :
    (List.range' 294 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 315 through 335.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_15 :
    (List.range' 315 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 336 through 356.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_16 :
    (List.range' 336 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 357 through 377.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_17 :
    (List.range' 357 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 378 through 398.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_18 :
    (List.range' 378 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 399 through 419.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_19 :
    (List.range' 399 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 420 through 440.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_20 :
    (List.range' 420 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 441 through 461.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_21 :
    (List.range' 441 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 462 through 482.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_22 :
    (List.range' 462 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 483 through 503.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_23 :
    (List.range' 483 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 504 through 524.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_24 :
    (List.range' 504 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 525 through 545.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_25 :
    (List.range' 525 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 546 through 566.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_26 :
    (List.range' 546 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 567 through 587.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_27 :
    (List.range' 567 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 588 through 608.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_28 :
    (List.range' 588 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 609 through 629.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_29 :
    (List.range' 609 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 630 through 650.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_30 :
    (List.range' 630 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 651 through 671.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_31 :
    (List.range' 651 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 672 through 692.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_32 :
    (List.range' 672 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 693 through 713.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_33 :
    (List.range' 693 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 714 through 734.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_34 :
    (List.range' 714 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 735 through 755.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate8_35 :
    (List.range' 735 21).all (fun j ↦
      decide ((reflectionOrbitTransition8 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- The bounded image and integer reflection equation for each stored vector.
Source: G34 v1.5, Appendix A; the preceding finite integer certificates. -/
theorem reflectionOrbitCertificate8 (j : Fin 756) :
    (reflectionOrbitTransition8 j.val) < 756 ∧
    ∀ k : Fin 6, 3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 j.val))) k =
      reflectionIntegerNumerator 8 ((reflectionOrbitEntry j.val)) k := by
  have hbound : j.val / 21 < 36 := by omega
  have hc : (List.range' (j.val / 21 * 21) 21).all (fun n ↦
      decide ((reflectionOrbitTransition8 n) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition8 n))) k =
          reflectionIntegerNumerator 8 ((reflectionOrbitEntry n)) k)) = true := by
    interval_cases h : j.val / 21
    · exact reflectionOrbitCertificate8_0
    · exact reflectionOrbitCertificate8_1
    · exact reflectionOrbitCertificate8_2
    · exact reflectionOrbitCertificate8_3
    · exact reflectionOrbitCertificate8_4
    · exact reflectionOrbitCertificate8_5
    · exact reflectionOrbitCertificate8_6
    · exact reflectionOrbitCertificate8_7
    · exact reflectionOrbitCertificate8_8
    · exact reflectionOrbitCertificate8_9
    · exact reflectionOrbitCertificate8_10
    · exact reflectionOrbitCertificate8_11
    · exact reflectionOrbitCertificate8_12
    · exact reflectionOrbitCertificate8_13
    · exact reflectionOrbitCertificate8_14
    · exact reflectionOrbitCertificate8_15
    · exact reflectionOrbitCertificate8_16
    · exact reflectionOrbitCertificate8_17
    · exact reflectionOrbitCertificate8_18
    · exact reflectionOrbitCertificate8_19
    · exact reflectionOrbitCertificate8_20
    · exact reflectionOrbitCertificate8_21
    · exact reflectionOrbitCertificate8_22
    · exact reflectionOrbitCertificate8_23
    · exact reflectionOrbitCertificate8_24
    · exact reflectionOrbitCertificate8_25
    · exact reflectionOrbitCertificate8_26
    · exact reflectionOrbitCertificate8_27
    · exact reflectionOrbitCertificate8_28
    · exact reflectionOrbitCertificate8_29
    · exact reflectionOrbitCertificate8_30
    · exact reflectionOrbitCertificate8_31
    · exact reflectionOrbitCertificate8_32
    · exact reflectionOrbitCertificate8_33
    · exact reflectionOrbitCertificate8_34
    · exact reflectionOrbitCertificate8_35
  have hm : j.val ∈ List.range' (j.val / 21 * 21) 21 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp hc j.val hm
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact h

#print axioms reflectionOrbitCertificate8
end HodgeLean.Foundations.Program.G34Native
