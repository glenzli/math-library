# 引理14.1：真实一般可求和正幂尾卷积

固定原修订 37c3c1b29ead8fc126872ee508b73188422f7a03；原34–45，锚 h-480fda4cc7ebaa57。唯一独立引理完整 proved。

| 真义务 | Lean |
| --- | --- |
| 真实反对角卷积及任意 k 重递推 | powerTailConvolution, powerTailConvPow, powerTailConvPow_one, powerTailConvPow_nonneg, powerTailConvPow_zero |
| 真非负 Cauchy 乘积及 k 重总质量 | powerTailConvPow_summable, powerTailConvPow_mass |
| 任意实际幂尾全域双侧幂界及可和性 | powerTail_ratio_limit, powerTail_ratio_bounded, powerTail_summable |
| 半段统一相对上界与固定移位比值极限 | powerTail_half_ratio, powerTail_shift_atTop, powerTail_shift_ratio |
| 实际归一化卷积在中点切分，严格支配 | powerTailHalfLeft, powerTailHalfRight, powerTail_half_split, powerTail_halfLeft_bound, powerTail_halfRight_bound |
| 二重卷积统一界、真两端极限 | powerTail_double_bound, powerTail_convolution_limit |
| 全部 k,n 的指数控制与固定 k 极限 | powerTail_uniform_pow, powerTail_fixed_pow_limit, powerTail_convolution_lemma |

以 true finite antidiagonal 为卷积，实际支配收敛在可和计数和上应用，完整严格原文，不以替代模型或特殊序列外推。
