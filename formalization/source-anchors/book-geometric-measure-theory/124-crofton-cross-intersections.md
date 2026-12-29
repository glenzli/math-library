# #h-b3ab9faca0b533b1 十字线段的实际截线计数

习题 #h-06ecf2169037b1cb（十字线段的实际截线计数）：在平面取 $E=([-1,1]\times\{0\})\cup(\{0\}\times[-1,1])$。对每个固定 $\theta$ 算 $\int_{\mathbb R}N_E(\theta,t)\,dt$，并由 Crofton 公式复算总长度。为什么公共原点与某条线段留在整条截线中的情况都不改变积分？

解答 #h-9b3601408d67ac42（对应 @h-06ecf2169037b1cb）：对水平线段，投影区间的长度是 $2|\cos\theta|$；只要不坍缩成一点，每个内部 $t$ 的截线恰交一个点，故计数积分等于这个长度。竖线段同理给 $2|\sin\theta|$。公共原点只影响 $t=0$ 的去重；若一整条线段落入某截线，也只影响这个 $t$，不贡献积分。因此
$$
\int_{\mathbb R}N_E(\theta,t)\,dt=2|\cos\theta|+2|\sin\theta|,
\qquad
\mathscr H^1(E)=\tfrac12(4+4)=4.
$$
