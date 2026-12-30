# #h-591d7e302d394985 圆盘两点插值

习题 #h-a914d36b363e4415（什么时候能插值两个点）：给定 $a,z\in\mathbb D$ 且 $a\ne z$，以及 $b,w\in\mathbb D$。求全纯圆盘自映射满足 $f(a)=b,f(z)=w$ 的存在及唯一条件。

解答 #h-e079809d6e51a679（对应 @h-a914d36b363e4415）：令 $u=\phi_a(z)\ne0,v=\phi_b(w)$，由 Schwarz–Pick 必须 $|v|\le|u|$。反过来 $c=v/u$，通过 $H(\zeta)=c\zeta$ 得 $f=\phi_b^{-1}\circ H\circ\phi_a$。等号时归一化函数由 Schwarz 刚性必为系数 $c$ 的旋转，解在圆盘上唯一；严格不等时选取非零足够小的实数 $\epsilon$，使 $|c|+2|\epsilon|<1$，令 $H_\epsilon(\zeta)=\zeta(c+\epsilon(\zeta-u))$。此为另一真实圆盘自映射，在 $0,u$ 的值相同，且在 $u/2$ 的值不同，故反变换后原问题也不唯一。
