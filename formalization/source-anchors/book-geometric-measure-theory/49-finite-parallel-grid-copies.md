# #h-0786bcd2c8dfb5db 有限多层平行副本

例 #h-5a0b5b466b93de63（有限多层平行副本）：设 $B\subset\mathbb R^n$ 有界非空，$t_1,\ldots,t_r$ 是互异实数，$r\ge1$。求 $Y=\bigcup_{i=1}^r(\{t_i\}\times B)$ 在充分小尺度下的格数及其上下盒维数。

**解。** 令 $F=\{t_1,\ldots,t_r\}$，则 $Y=F\times B$。若 $r\ge2$，当 $\delta$ 不大于这些点的最小间距时，一个半开区间格不可能容纳其中两点；若 $r=1$，每个尺度都只占一格。因此充分细时 $M_\delta(F)=r$，由回顾 5.2，$M_\delta(Y)=rM_\delta(B)$。又因为 $\log r/\log(1/\delta)\to0$，所以 $\dim_{\mathrm B}F=0$。推论 5.5 所用的两条公式给出 $\ell_Y=\ell_B$、$u_Y=u_B$，不要求 $B$ 本身有盒维数。
