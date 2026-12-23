module

public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitSpanning
public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate0

@[expose] public section

/-! # Integer reflection certificate 2 -/
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
namespace HodgeLean.Foundations.Program.G34Native

/-- Indices of the images under printed reflection 2.
Source: G34 v1.5, Appendix A, reflection formula; verified by the integer identity below. -/
def reflectionOrbitTransitionBlocks1 : Array (Array Nat) := #[
  #[0, 8, 2, 20, 4, 5, 6, 7, 1, 9, 42, 11, 43, 63, 45, 15, 16, 51, 18, 19, 3, 100, 101, 103, 85, 25, 26],
  #[52, 133, 29, 141, 31, 32, 33, 34, 35, 162, 37, 172, 173, 40, 182, 10, 12, 117, 14, 86, 47, 48, 212, 50, 17, 27, 184],
  #[54, 55, 236, 186, 244, 188, 189, 256, 191, 13, 183, 262, 264, 269, 193, 274, 84, 196, 197, 73, 287, 75, 292, 77, 78, 221, 80],
  #[306, 82, 83, 70, 24, 46, 163, 88, 308, 90, 295, 92, 270, 94, 95, 96, 97, 345, 99, 21, 22, 102, 23, 364, 353, 355, 357],
  #[227, 358, 302, 361, 384, 164, 114, 362, 392, 44, 278, 320, 194, 121, 321, 402, 124, 125, 222, 127, 157, 129, 223, 131, 224, 28, 134],
  #[416, 136, 423, 138, 387, 140, 30, 432, 349, 144, 420, 146, 147, 148, 454, 455, 151, 461, 462, 464, 155, 156, 128, 158, 282, 160, 161],
  #[36, 87, 113, 165, 166, 472, 168, 169, 470, 171, 38, 39, 174, 484, 489, 177, 178, 179, 494, 181, 41, 64, 53, 499, 57, 468, 59],
  #[60, 393, 62, 192, 68, 120, 276, 71, 72, 303, 199, 322, 201, 202, 394, 204, 532, 206, 207, 208, 535, 210, 211, 49, 527, 540, 542],
  #[216, 497, 218, 219, 220, 79, 126, 130, 132, 225, 483, 108, 498, 229, 233, 413, 232, 230, 234, 250, 56, 555, 283, 239, 563, 241, 409],
  #[503, 58, 570, 571, 247, 248, 410, 235, 339, 508, 579, 510, 550, 61, 257, 500, 515, 260, 266, 65, 263, 66, 265, 261, 414, 268, 67],
  #[93, 319, 401, 589, 69, 407, 195, 277, 118, 566, 317, 281, 159, 238, 520, 285, 286, 74, 288, 599, 290, 600, 76, 608, 294, 91, 296],
  #[590, 298, 615, 300, 301, 110, 198, 304, 602, 81, 326, 89, 614, 310, 622, 312, 313, 626, 315, 316, 280, 318, 271, 119, 122, 200, 323],
  #[381, 325, 307, 329, 328, 327, 609, 331, 332, 587, 334, 335, 336, 337, 338, 251, 340, 639, 385, 641, 344, 98, 403, 405, 348, 143, 350],
  #[646, 560, 105, 369, 106, 356, 107, 109, 359, 360, 111, 115, 576, 104, 643, 404, 644, 368, 354, 651, 378, 446, 373, 553, 648, 512, 377],
  #[371, 511, 380, 324, 382, 588, 112, 342, 386, 139, 388, 596, 664, 595, 116, 190, 203, 565, 545, 541, 398, 399, 400, 272, 123, 346, 366],
  #[347, 430, 275, 601, 242, 249, 411, 412, 231, 267, 495, 135, 434, 418, 677, 145, 537, 422, 137, 674, 686, 668, 427, 428, 580, 406, 649],
  #[142, 691, 417, 592, 645, 437, 438, 679, 440, 680, 697, 699, 444, 445, 372, 447, 448, 449, 701, 451, 452, 654, 149, 150, 456, 505, 458],
  #[709, 460, 152, 153, 463, 154, 657, 466, 467, 187, 711, 170, 585, 167, 473, 474, 475, 586, 712, 713, 630, 552, 716, 482, 226, 175, 485],
  #[717, 492, 575, 176, 490, 491, 487, 720, 180, 415, 496, 217, 228, 185, 258, 558, 597, 243, 504, 457, 506, 507, 252, 666, 254, 379, 376],
  #[667, 514, 259, 516, 522, 518, 519, 284, 577, 517, 523, 524, 673, 632, 213, 528, 529, 530, 531, 205, 661, 562, 209, 536, 421, 538, 583],
  #[214, 397, 215, 543, 727, 396, 546, 547, 548, 549, 255, 551, 480, 374, 554, 237, 556, 557, 501, 559, 352, 719, 534, 240, 564, 395, 279],
  #[722, 690, 598, 245, 246, 572, 573, 574, 488, 363, 521, 726, 253, 429, 581, 582, 539, 584, 471, 476, 333, 383, 273, 297, 591, 435, 604],
  #[631, 391, 389, 502, 569, 289, 291, 408, 305, 629, 593, 685, 606, 735, 293, 330, 610, 616, 721, 613, 309, 299, 611, 617, 618, 619, 620],
  #[710, 311, 623, 624, 625, 314, 627, 628, 603, 479, 594, 526, 658, 634, 737, 738, 637, 638, 341, 725, 343, 671, 365, 367, 436, 351, 647],
  #[375, 431, 672, 370, 652, 653, 453, 742, 656, 465, 633, 659, 660, 533, 662, 663, 390, 748, 509, 513, 426, 669, 670, 642, 650, 525, 424],
  #[675, 676, 419, 736, 439, 441, 681, 696, 683, 684, 605, 425, 687, 688, 689, 568, 433, 749, 747, 694, 695, 682, 442, 698, 443, 700, 450],
  #[702, 703, 753, 733, 706, 723, 708, 459, 621, 469, 477, 478, 714, 715, 481, 486, 718, 561, 493, 612, 567, 707, 724, 640, 578, 544, 728],
  #[729, 730, 731, 755, 705, 734, 607, 678, 635, 636, 739, 740, 741, 655, 743, 744, 745, 746, 693, 665, 692, 750, 751, 752, 704, 754, 732]
 ]

/-- Bounded lookup of the image index.
Source: the explicit integer reflection certificate below. -/
def reflectionOrbitTransition1 (j : Nat) : Nat :=
  (reflectionOrbitTransitionBlocks1[j / 27]!)[j % 27]!

/-- Integer identities for orbit entries 0 through 20.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_0 :
    (List.range' 0 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 21 through 41.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_1 :
    (List.range' 21 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 42 through 62.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_2 :
    (List.range' 42 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 63 through 83.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_3 :
    (List.range' 63 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 84 through 104.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_4 :
    (List.range' 84 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 105 through 125.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_5 :
    (List.range' 105 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 126 through 146.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_6 :
    (List.range' 126 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 147 through 167.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_7 :
    (List.range' 147 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 168 through 188.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_8 :
    (List.range' 168 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 189 through 209.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_9 :
    (List.range' 189 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 210 through 230.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_10 :
    (List.range' 210 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 231 through 251.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_11 :
    (List.range' 231 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 252 through 272.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_12 :
    (List.range' 252 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 273 through 293.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_13 :
    (List.range' 273 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 294 through 314.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_14 :
    (List.range' 294 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 315 through 335.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_15 :
    (List.range' 315 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 336 through 356.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_16 :
    (List.range' 336 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 357 through 377.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_17 :
    (List.range' 357 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 378 through 398.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_18 :
    (List.range' 378 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 399 through 419.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_19 :
    (List.range' 399 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 420 through 440.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_20 :
    (List.range' 420 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 441 through 461.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_21 :
    (List.range' 441 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 462 through 482.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_22 :
    (List.range' 462 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 483 through 503.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_23 :
    (List.range' 483 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 504 through 524.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_24 :
    (List.range' 504 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 525 through 545.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_25 :
    (List.range' 525 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 546 through 566.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_26 :
    (List.range' 546 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 567 through 587.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_27 :
    (List.range' 567 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 588 through 608.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_28 :
    (List.range' 588 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 609 through 629.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_29 :
    (List.range' 609 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 630 through 650.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_30 :
    (List.range' 630 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 651 through 671.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_31 :
    (List.range' 651 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 672 through 692.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_32 :
    (List.range' 672 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 693 through 713.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_33 :
    (List.range' 693 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 714 through 734.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_34 :
    (List.range' 714 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 735 through 755.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate1_35 :
    (List.range' 735 21).all (fun j ↦
      decide ((reflectionOrbitTransition1 j) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- The bounded image and integer reflection equation for each stored vector.
Source: G34 v1.5, Appendix A; the preceding finite integer certificates. -/
theorem reflectionOrbitCertificate1 (j : Fin 756) :
    (reflectionOrbitTransition1 j.val) < 756 ∧
    ∀ k : Fin 6, 3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 j.val))) k =
      reflectionIntegerNumerator 1 ((reflectionOrbitEntry j.val)) k := by
  have hbound : j.val / 21 < 36 := by omega
  have hc : (List.range' (j.val / 21 * 21) 21).all (fun n ↦
      decide ((reflectionOrbitTransition1 n) < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry ((reflectionOrbitTransition1 n))) k =
          reflectionIntegerNumerator 1 ((reflectionOrbitEntry n)) k)) = true := by
    interval_cases h : j.val / 21
    · exact reflectionOrbitCertificate1_0
    · exact reflectionOrbitCertificate1_1
    · exact reflectionOrbitCertificate1_2
    · exact reflectionOrbitCertificate1_3
    · exact reflectionOrbitCertificate1_4
    · exact reflectionOrbitCertificate1_5
    · exact reflectionOrbitCertificate1_6
    · exact reflectionOrbitCertificate1_7
    · exact reflectionOrbitCertificate1_8
    · exact reflectionOrbitCertificate1_9
    · exact reflectionOrbitCertificate1_10
    · exact reflectionOrbitCertificate1_11
    · exact reflectionOrbitCertificate1_12
    · exact reflectionOrbitCertificate1_13
    · exact reflectionOrbitCertificate1_14
    · exact reflectionOrbitCertificate1_15
    · exact reflectionOrbitCertificate1_16
    · exact reflectionOrbitCertificate1_17
    · exact reflectionOrbitCertificate1_18
    · exact reflectionOrbitCertificate1_19
    · exact reflectionOrbitCertificate1_20
    · exact reflectionOrbitCertificate1_21
    · exact reflectionOrbitCertificate1_22
    · exact reflectionOrbitCertificate1_23
    · exact reflectionOrbitCertificate1_24
    · exact reflectionOrbitCertificate1_25
    · exact reflectionOrbitCertificate1_26
    · exact reflectionOrbitCertificate1_27
    · exact reflectionOrbitCertificate1_28
    · exact reflectionOrbitCertificate1_29
    · exact reflectionOrbitCertificate1_30
    · exact reflectionOrbitCertificate1_31
    · exact reflectionOrbitCertificate1_32
    · exact reflectionOrbitCertificate1_33
    · exact reflectionOrbitCertificate1_34
    · exact reflectionOrbitCertificate1_35
  have hm : j.val ∈ List.range' (j.val / 21 * 21) 21 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp hc j.val hm
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact h

#print axioms reflectionOrbitCertificate1
end HodgeLean.Foundations.Program.G34Native
