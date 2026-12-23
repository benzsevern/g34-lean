module

public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitData

@[expose] public section

/-! # Integer reflection certificate 1 -/
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
namespace HodgeLean.Foundations.Program.G34Native

/-- Indices of the images under printed reflection 1.
Source: G34 v1.5, Appendix A, reflection formula; verified by the integer identity below. -/
def reflectionOrbitTransition0 : Array Nat := #[
  1, 0, 2, 19, 24, 28, 6, 36, 8, 46, 51, 11, 56, 13, 67, 74, 81, 64, 76, 3, 20,
  104, 108, 110, 4, 123, 128, 131, 5, 29, 99, 143, 32, 107, 153, 159, 7, 37, 171, 101, 176, 181,
  183, 185, 192, 187, 9, 47, 205, 211, 215, 10, 52, 225, 54, 233, 12, 75, 200, 248, 147, 255, 210,
  260, 17, 121, 165, 14, 88, 273, 70, 281, 72, 73, 15, 57, 18, 295, 299, 79, 80, 16, 82, 314,
  161, 85, 86, 323, 68, 288, 90, 91, 92, 156, 94, 95, 339, 342, 98, 30, 352, 39, 266, 354, 21,
  140, 106, 33, 22, 109, 23, 380, 258, 386, 355, 219, 391, 117, 118, 396, 384, 65, 122, 25, 406, 276,
  126, 127, 26, 129, 130, 27, 414, 133, 347, 387, 136, 137, 426, 424, 105, 141, 254, 31, 372, 440, 442,
  60, 148, 257, 432, 217, 460, 34, 154, 155, 93, 157, 158, 35, 375, 84, 162, 163, 164, 66, 464, 475,
  479, 481, 267, 38, 172, 227, 174, 175, 40, 177, 178, 404, 180, 41, 182, 42, 184, 43, 186, 45, 188,
  189, 511, 191, 44, 193, 500, 195, 196, 496, 521, 522, 58, 527, 493, 243, 245, 48, 206, 207, 534, 209,
  62, 49, 212, 213, 503, 50, 216, 151, 505, 115, 220, 338, 551, 412, 470, 53, 226, 173, 555, 374, 230,
  285, 471, 55, 234, 235, 499, 525, 546, 558, 329, 429, 550, 203, 569, 204, 246, 247, 59, 576, 294, 251,
  578, 253, 142, 61, 409, 149, 112, 545, 63, 261, 262, 263, 264, 583, 102, 170, 268, 468, 270, 312, 272,
  69, 594, 467, 125, 488, 523, 410, 485, 71, 282, 283, 350, 231, 401, 287, 89, 327, 290, 309, 292, 293,
  250, 77, 296, 297, 298, 78, 378, 301, 369, 436, 608, 606, 306, 307, 308, 291, 469, 311, 271, 607, 83,
  315, 316, 317, 318, 319, 515, 377, 598, 87, 392, 325, 619, 289, 605, 240, 634, 622, 419, 383, 334, 345,
  365, 376, 221, 96, 340, 452, 97, 451, 592, 335, 379, 134, 348, 349, 284, 351, 100, 353, 103, 114, 356,
  357, 647, 359, 535, 361, 362, 566, 560, 336, 366, 367, 368, 302, 653, 371, 144, 373, 229, 160, 337, 321,
  300, 346, 111, 595, 382, 333, 120, 385, 113, 135, 388, 492, 390, 116, 324, 403, 540, 538, 119, 397, 398,
  399, 400, 286, 402, 393, 179, 405, 124, 407, 408, 256, 279, 667, 223, 413, 132, 415, 674, 660, 418, 332,
  420, 514, 422, 684, 139, 437, 138, 427, 567, 241, 430, 445, 150, 433, 434, 435, 303, 425, 438, 439, 145,
  611, 146, 443, 444, 431, 446, 447, 693, 699, 703, 343, 341, 616, 454, 510, 456, 457, 458, 459, 152, 461,
  462, 463, 166, 474, 466, 275, 269, 310, 224, 232, 472, 473, 465, 167, 476, 477, 588, 168, 572, 169, 495,
  559, 548, 280, 718, 533, 277, 489, 494, 658, 389, 202, 490, 482, 197, 497, 673, 236, 194, 501, 721, 214,
  671, 218, 506, 590, 725, 702, 455, 190, 512, 513, 421, 320, 710, 517, 727, 519, 520, 198, 199, 278, 524,
  237, 526, 201, 528, 529, 530, 531, 532, 487, 208, 360, 536, 537, 395, 539, 394, 669, 542, 543, 544, 259,
  238, 547, 484, 549, 242, 222, 552, 553, 554, 228, 556, 557, 239, 483, 364, 676, 562, 599, 564, 565, 363,
  428, 568, 244, 570, 706, 480, 690, 586, 575, 249, 645, 252, 638, 580, 581, 582, 265, 584, 585, 574, 713,
  478, 631, 507, 632, 344, 597, 274, 381, 661, 593, 322, 563, 636, 662, 602, 603, 612, 328, 305, 313, 304,
  609, 737, 441, 604, 646, 738, 615, 453, 617, 705, 326, 620, 621, 331, 623, 624, 625, 626, 627, 712, 637,
  630, 589, 591, 633, 330, 635, 600, 629, 579, 639, 726, 641, 642, 643, 663, 577, 613, 358, 648, 649, 688,
  651, 682, 370, 680, 683, 656, 657, 491, 665, 417, 596, 601, 644, 744, 659, 666, 411, 668, 541, 670, 504,
  672, 498, 416, 736, 561, 677, 678, 695, 654, 692, 652, 655, 423, 685, 686, 687, 650, 689, 573, 752, 681,
  448, 694, 679, 696, 697, 698, 449, 700, 701, 509, 450, 704, 618, 571, 743, 709, 708, 516, 711, 628, 587,
  714, 715, 716, 717, 486, 719, 720, 502, 722, 723, 732, 508, 640, 518, 728, 729, 753, 731, 724, 733, 734,
  735, 675, 610, 614, 739, 740, 741, 742, 707, 664, 745, 746, 747, 748, 749, 750, 751, 691, 730, 754, 755
 ]

/-- Integer identities for orbit entries 0 through 20.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_0 :
    (List.range' 0 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 21 through 41.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_1 :
    (List.range' 21 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 42 through 62.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_2 :
    (List.range' 42 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 63 through 83.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_3 :
    (List.range' 63 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 84 through 104.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_4 :
    (List.range' 84 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 105 through 125.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_5 :
    (List.range' 105 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 126 through 146.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_6 :
    (List.range' 126 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 147 through 167.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_7 :
    (List.range' 147 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 168 through 188.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_8 :
    (List.range' 168 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 189 through 209.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_9 :
    (List.range' 189 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 210 through 230.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_10 :
    (List.range' 210 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 231 through 251.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_11 :
    (List.range' 231 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 252 through 272.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_12 :
    (List.range' 252 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 273 through 293.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_13 :
    (List.range' 273 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 294 through 314.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_14 :
    (List.range' 294 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 315 through 335.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_15 :
    (List.range' 315 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 336 through 356.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_16 :
    (List.range' 336 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 357 through 377.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_17 :
    (List.range' 357 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 378 through 398.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_18 :
    (List.range' 378 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 399 through 419.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_19 :
    (List.range' 399 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 420 through 440.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_20 :
    (List.range' 420 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 441 through 461.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_21 :
    (List.range' 441 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 462 through 482.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_22 :
    (List.range' 462 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 483 through 503.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_23 :
    (List.range' 483 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 504 through 524.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_24 :
    (List.range' 504 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 525 through 545.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_25 :
    (List.range' 525 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 546 through 566.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_26 :
    (List.range' 546 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 567 through 587.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_27 :
    (List.range' 567 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 588 through 608.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_28 :
    (List.range' 588 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 609 through 629.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_29 :
    (List.range' 609 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 630 through 650.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_30 :
    (List.range' 630 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 651 through 671.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_31 :
    (List.range' 651 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 672 through 692.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_32 :
    (List.range' 672 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 693 through 713.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_33 :
    (List.range' 693 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 714 through 734.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_34 :
    (List.range' 714 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- Integer identities for orbit entries 735 through 755.
Source: G34 v1.5, Appendix A; exact integer arithmetic. -/
theorem reflectionOrbitCertificate0_35 :
    (List.range' 735 21).all (fun j ↦
      decide (reflectionOrbitTransition0[j]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry j)) k)) = true := by
  decide +kernel

/-- The bounded image and integer reflection equation for each stored vector.
Source: G34 v1.5, Appendix A; the preceding finite integer certificates. -/
theorem reflectionOrbitCertificate0 (j : Fin 756) :
    reflectionOrbitTransition0[j.val]! < 756 ∧
    ∀ k : Fin 6, 3 * (reflectionOrbitEntry (reflectionOrbitTransition0[j.val]!)) k =
      reflectionIntegerNumerator 0 ((reflectionOrbitEntry j.val)) k := by
  have hbound : j.val / 21 < 36 := by omega
  have hc : (List.range' (j.val / 21 * 21) 21).all (fun n ↦
      decide (reflectionOrbitTransition0[n]! < 756) &&
      decide (∀ k : Fin 6,
        3 * (reflectionOrbitEntry (reflectionOrbitTransition0[n]!)) k =
          reflectionIntegerNumerator 0 ((reflectionOrbitEntry n)) k)) = true := by
    interval_cases h : j.val / 21
    · exact reflectionOrbitCertificate0_0
    · exact reflectionOrbitCertificate0_1
    · exact reflectionOrbitCertificate0_2
    · exact reflectionOrbitCertificate0_3
    · exact reflectionOrbitCertificate0_4
    · exact reflectionOrbitCertificate0_5
    · exact reflectionOrbitCertificate0_6
    · exact reflectionOrbitCertificate0_7
    · exact reflectionOrbitCertificate0_8
    · exact reflectionOrbitCertificate0_9
    · exact reflectionOrbitCertificate0_10
    · exact reflectionOrbitCertificate0_11
    · exact reflectionOrbitCertificate0_12
    · exact reflectionOrbitCertificate0_13
    · exact reflectionOrbitCertificate0_14
    · exact reflectionOrbitCertificate0_15
    · exact reflectionOrbitCertificate0_16
    · exact reflectionOrbitCertificate0_17
    · exact reflectionOrbitCertificate0_18
    · exact reflectionOrbitCertificate0_19
    · exact reflectionOrbitCertificate0_20
    · exact reflectionOrbitCertificate0_21
    · exact reflectionOrbitCertificate0_22
    · exact reflectionOrbitCertificate0_23
    · exact reflectionOrbitCertificate0_24
    · exact reflectionOrbitCertificate0_25
    · exact reflectionOrbitCertificate0_26
    · exact reflectionOrbitCertificate0_27
    · exact reflectionOrbitCertificate0_28
    · exact reflectionOrbitCertificate0_29
    · exact reflectionOrbitCertificate0_30
    · exact reflectionOrbitCertificate0_31
    · exact reflectionOrbitCertificate0_32
    · exact reflectionOrbitCertificate0_33
    · exact reflectionOrbitCertificate0_34
    · exact reflectionOrbitCertificate0_35
  have hm : j.val ∈ List.range' (j.val / 21 * 21) 21 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp hc j.val hm
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact h

#print axioms reflectionOrbitCertificate0
end HodgeLean.Foundations.Program.G34Native
