# #h-2e49f4fae61be9f5 Kelvin 蠕变的两种相对衰减率

习题 #h-6cf70f3dfa7560d2（两种衰减率哪个更大）。 对定义 4.1 中 $n\ge1$ 的模型，记距终值的差为 $D(t)=J_\infty-J(t)$。对 $t>0$，比较差额的相对衰减率 $r_D=-D'/D$ 和柔量增长率的相对衰减率 $r_v=-J''/J'$，并找出在有限时刻取等的条件。利用第三章练习 3.3，判断两种衰减率各自的单调性和长时极限。

解答 #h-a7bbc0749eb85932（对应 @h-6cf70f3dfa7560d2）。令 $\lambda_i=1/\tau_i$、$b_i=w_i e^{-\lambda_i t}>0$。由式 (4.3) 和式 (4.4)，$D=\sum_i b_i$、$J'=\sum_i b_i\lambda_i$、$-J''=\sum_i b_i\lambda_i^2$。因此
$$
r_D=\frac{\sum_i b_i\lambda_i}{\sum_i b_i},\qquad
r_v=\frac{\sum_i b_i\lambda_i^2}{\sum_i b_i\lambda_i}.
$$
两分母均为正。通分并将分子中的非对角项配对，得到
$$
r_v-r_D=
\frac{\sum_{i<j}b_i b_j(\lambda_i-\lambda_j)^2}
     {(\sum_i b_i)(\sum_i b_i\lambda_i)}\ge0.
$$
在任何有限 $t$ 时各 $b_i$ 仍严格为正，所以取等当且仅当所有迟滞时间相同。也就是说，增长率的相对衰减至少与差额的相对衰减一样快。

$D$ 与 $J'$ 都是有限正指数和，率集同为 $\{\lambda_i\}$，系数分别为 $w_i$ 和 $w_i\lambda_i$。第三章练习 3.3 的对数衰减率结论适用于这两个和：两种衰减率均不增，多速率时均严格下降，同速率时均恒定；两者都趋于最小速率 $1/\max_i\tau_i$。
