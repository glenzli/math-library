# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 排序后有 $(b_1,b_2,b_3,b_4)=(4,2,2,0)$，相应的部分和为 $4,6,8,8$。命题 1.3 给出：在 $0<t\le1$ 时，费用为 $4t$；从 $1$ 到 $3$，两段的斜率都是 $2$，而 $K(1,a)=4$；从 $3$ 起，剩余斜率为零。因此
$$
K(t,a)=
\begin{cases}
4t,&0<t\le1,\\
2+2t,&1<t<3,\\
8,&t\ge3.
\end{cases}
$$

当 $t=2$ 时，命题 1.3 给出的最优门槛区间是 $[b_3,b_2]=[2,2]$。按命题 1.2 回到原坐标截断，唯一的最佳拆分为
$$
u=(-2,0,0,0),\qquad v=(-2,2,-2,0).
$$
费用为 $2+2\cdot2=6$。

当 $t=3$ 时，最优门槛为 $s\in[b_4,b_3]=[0,2]$。对这些 $s$，第一个和第三个坐标截断后仍取负号，所以所有最佳拆分为
$$
u=(s-4,2-s,s-2,0),\qquad v=(-s,s,-s,0),
\qquad 0\le s\le2.
$$
此时 $\|u\|_1=8-3s$，$\|v\|_\infty=s$，费用恒为 $8$。命题 1.2 的反向结论排除了其他拆分。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 用命题 1.3 的排序记号。由于 $a\ne0$，有 $1\le m\le r\le n$。命题 1.2 验证过两个端点的费用：$F_{t,a}(M)=tM$，$F_{t,a}(0)=\|a\|_1$。因此要分别判定 $M$ 和 $0$ 何时是最小点。

对于 $M$，有 $b_m=M>b_{m+1}$。若 $t\le m$，所有正长度区间的编号 $j$ 都至少为 $m$，因为 $j<m$ 时两端都等于 $M$。由式 (1.3)，各段的斜率 $t-j$ 都非正，所以 $F_{t,a}$ 一路不增，$M$ 是最小点。若 $t>m$，则在正长度区间 $[b_{m+1},M]$ 上斜率 $t-m>0$，有 $F_{t,a}(b_{m+1})<F_{t,a}(M)$，故 $M$ 不是最小点。

对于 $0$，有 $b_r>0=b_{r+1}$。若 $t\ge r$，所有正长度区间的编号 $j$ 都至多为 $r$，各段斜率 $t-j$ 都非负，所以 $0$ 是最小点。若 $t<r$，则在 $[0,b_r]$ 上斜率 $t-r<0$，有 $F_{t,a}(b_r)<F_{t,a}(0)$，故 $0$ 不是最小点。

两种整笔拆分同时最优，当且仅当 $r\le t\le m$。由于 $m\le r$，这等价于 $t=m=r$。也就是说，所有非零坐标的绝对值必须相同，而且价格恰好等于非零坐标的个数。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 对任意 $a\in\mathbb R^n$，命题 1.3 在整数处给出
$$
K(j,a)=\sum_{i=1}^j b_i
\qquad (1\le j\le n).
$$
这里 $j<n$ 时取式 (1.2) 中的 $k=j$，$j=n$ 时用该式的第二行。令 $C_j=K(j,a)$（$1\le j\le n$），并另记 $C_0=0$，只是为了记空和。相邻的两个部分和相减，就得到 $b_j=C_j-C_{j-1}$。因此整数处的费用相同就能逐项恢复相同的绝对值序列。反过来，序列相同就有相同的部分和，故整数处费用相同。

对给定的 $A_1,\ldots,A_n$，置 $A_0=0$，并令 $\Delta_j=A_j-A_{j-1}$。充要条件是
$$
\Delta_1\ge\Delta_2\ge\cdots\ge\Delta_n\ge0.
$$
必要性来自上面的恢复公式：差值必须是已经从大到小排好的绝对值。若条件成立，取 $a=(\Delta_1,\ldots,\Delta_n)$。它的绝对值已经排好序，且前 $j$ 项之和为 $\sum_{i=1}^j(A_i-A_{i-1})=A_j$。由整数处的费用公式，这个 $a$ 满足要求。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 令 $c=\min\{1,t\}>0$。对定义 1.1 中任一拆分 $a=u+v$，有
$$
\|u\|_1+t\|v\|_\infty
\ge c(\|u\|_\infty+\|v\|_\infty)
\ge c\|a\|_\infty.
$$
第一步用到 $\|u\|_1\ge\|u\|_\infty$，第二步是逐坐标应用绝对值的三角不等式后取最大值。取下确界，得到 $K(t,a)\ge c\|a\|_\infty$。所以非零向量的值为正；零向量的值为零，因为它有零费用的拆分。

对实数 $\alpha\ne0$，映射 $(u,v)\mapsto(\alpha u,\alpha v)$ 把 $a$ 的所有拆分一一对应到 $\alpha a$ 的所有拆分，并将费用乘以 $|\alpha|$，故 $K(t,\alpha a)=|\alpha|K(t,a)$。当 $\alpha=0$ 时，两边都为零。

给定 $a,d\in\mathbb R^n$，由命题 1.2，分别取到最佳拆分 $a=u_a+v_a$ 和 $d=u_d+v_d$。将它们相加，得到 $a+d$ 的一个拆分。由定义 1.1，
$$
K(t,a+d)
\le \|u_a+u_d\|_1+t\|v_a+v_d\|_\infty
\le K(t,a)+K(t,d).
$$
第二步的两个范数不等式分别由逐项绝对值不等式后求和、取最大值得到。这证明了范数的三角不等式。

下界系数 $c$ 已经可用。取 $a=(1,0,\ldots,0)$，命题 1.2 中的 $F_{t,a}(s)=1+(t-1)s$（$0\le s\le1$），最小值是 $\min\{1,t\}$，恰好取到下界。故最大的 $L$ 为 $\min\{1,t\}$。

另一方面，比较 $(a,0)$ 与 $(0,a)$ 两个拆分，得到
$$
K(t,a)\le\min\{\|a\|_1,t\|a\|_\infty\}
\le\min\{n,t\}\|a\|_\infty.
$$
取 $a=(1,\ldots,1)$ 时，命题 1.2 中的函数为 $n+(t-n)s$（$0\le s\le1$），最小值是 $\min\{n,t\}$，恰好取到上界。故最小的 $U$ 为 $\min\{n,t\}$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 记 $M=\|a\|_\infty$。由命题 1.2，对同一个 $s\in[0,M]$，函数 $F_{t,a}(s)$ 中只有 $ts$ 随 $t$ 变化，故
$$
F_{\tau,a}(s)=\lambda F_{t_1,a}(s)+(1-\lambda)F_{t_2,a}(s).
$$
令 $s_\tau$ 为 $\tau$ 的一个最优门槛。把 $s_\tau$ 代入上式，左边是 $K(\tau,a)$；右边两项分别不低于 $\lambda K(t_1,a)$ 和 $(1-\lambda)K(t_2,a)$，得到所求不等式。

若不等式取等，由于两个权重都严格为正，右边两项必须各自取到下界。于是 $s_\tau$ 同时是 $t_1,t_2$ 的最优门槛。反过来，若 $s_*$ 是共同的最优门槛，则
$$
K(\tau,a)\le F_{\tau,a}(s_*)
=\lambda K(t_1,a)+(1-\lambda)K(t_2,a).
$$
与已证的不等式合用，便得到等号。

一旦对某个 $\lambda\in(0,1)$ 取等，就有共同的最优门槛；用同一门槛重复上面的论证，对每个 $\lambda\in(0,1)$ 都会取等。也就是说，等号成立当且仅当 $K(t,a)$ 在 $[t_1,t_2]$ 上与连接两端的直线重合。

由命题 1.3 的式 (1.2)，各段在整数处连续接合，且在整数 $m$（$1\le m\le n$）两侧的斜率分别是 $b_m$ 和 $b_{m+1}$。若开区间内有这样的 $m$ 满足 $b_m>b_{m+1}$，两段斜率不同，不可能同在一条直线上。若没有这样的 $m$，区间内每次接合的两段都同斜率、同接点，合起来就是一条直线。故等号的判据为：**对每个满足 $1\le m\le n$ 且 $t_1<m<t_2$ 的整数 $m$，都有 $b_m=b_{m+1}$。** 端点恰好是断点不影响此判据，因为区间只用到该端点内侧的线段。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1。** 若 $T$ 存在，则对 $x\in A_0\cap A_1$，$T_0x$ 和 $T_1x$ 都等于 $Tx$，所以取值一致。

反过来，设两端的取值在交集上一致。对 $x=x_0+x_1$，其中 $x_i\in A_i$，定义 $Tx=T_0x_0+T_1x_1$，右边属于 $B_0+B_1$。若另有拆分 $x=x'_0+x'_1$，则按定义 2.1，等式在 $A$ 的环境空间里成立，故
$$
d=x_0-x'_0=x'_1-x_1\in A_0\cap A_1.
$$
两种定义给出的差是 $T_0d-T_1d=0$，所以取值与拆分无关。对两个对象，可用各自拆分的逐项和来拆分它们的和；对一个对象的标量倍数，可逐项缩放拆分。由 $T_0,T_1$ 的线性性，$T$ 也是线性的。对 $x\in A_i$，把全部 $x$ 放在第 $i$ 端便得 $Tx=T_ix$。而任何满足所需限制的线性映射，都必须把 $x_0+x_1$ 送到 $T_0x_0+T_1x_1$，所以它唯一。

例如四个端点都取带绝对值范数的 $\mathbb R$，令 $T_0x=x$、$T_1x=2x$。两者各自有界，却在交集中的 $1$ 上取值不同，不能拼成一个映射。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2。** 交换端点不改变相容性，也不改变和空间。对拆分 $x=x_0+x_1$、$x_i\in A_i$，交换后的费用为
$$
\|x_1\|_{A_1}+t\|x_0\|_{A_0}
=t\bigl(\|x_0\|_{A_0}+t^{-1}\|x_1\|_{A_1}\bigr).
$$
拆分一一对应，所以按定义 2.1 取下确界得 $K_{A'}(t,x)=tK_A(1/t,x)$。于是
$$
t^{-\theta}K_{A'}(t,x)=(1/t)^{-(1-\theta)}K_A(1/t,x).
$$
对有限 $q$，在定义 2.3 中换元 $s=1/t$，积分的两端交换，$dt/t$ 变成 $-ds/s$，两边的积分相同。对 $q=\infty$，$1/t$ 遍历所有正数，所以上确界相同。这给出整个和空间上允许取 $+\infty$ 的量的等式，因此两边的有限值集合相同，范数也相同。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3。** 写 $\alpha=u_n$、$\beta=v_n$，并记 $t_0=\alpha/\beta>0$。命题 2.6 给出 $K_A(t,ae_n)=|a|\min(\alpha,t\beta)$。定义 2.3 的读数在 $0<t\le t_0$ 上是 $|a|\beta t^{1-\theta}$，在 $t\ge t_0$ 上是 $|a|\alpha t^{-\theta}$。

对有限 $q$，分两段积分，有
$$
\begin{aligned}
\|ae_n\|_{A_{\theta,q}}^q
&=|a|^q\left(
\frac{\beta^q t_0^{q(1-\theta)}}{q(1-\theta)}
+\frac{\alpha^q t_0^{-q\theta}}{q\theta}\right)\\
&=\frac{(|a|\alpha^{1-\theta}\beta^\theta)^q}{q\theta(1-\theta)}.
\end{aligned}
$$
故范数为 $|a|\alpha^{1-\theta}\beta^\theta[q\theta(1-\theta)]^{-1/q}$。当 $a\ne0$ 时，读数在第一段严格递增，在第二段严格递减，因此上确界恰在 $t=t_0$ 取得，$\|ae_n\|_{A_{\theta,\infty}}=|a|\alpha^{1-\theta}\beta^\theta$。当 $a=0$ 时，所有读数都是零。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4。** 在第一端，$\|R(u,v)\|_{A_0}=|v|+4|u|\le4\|(u,v)\|_{A_0}$，取 $(1,0)$ 达到等号。在第二端，$\|R(u,v)\|_{A_1}=4|v|+|u|\le4\|(u,v)\|_{A_1}$，取 $(0,1)$ 达到等号。所以两个端点算子范数都是 $4$。两端是同一 $\mathbb R^2$ 上的加权绝对值和范数，构成相容空间对；$R$ 是整个和空间上的同一个线性映射。定理 2.5 因而给出上界 $4$。

命题 2.6 对此处的两个坐标给出
$$
\|(u,v)\|_{A_{\theta,1}}
=\frac{4^\theta|u|+4^{1-\theta}|v|}{\theta(1-\theta)}.
$$
交换两项后，$|u|$ 的系数变为原来的 $4^{1-2\theta}$ 倍，$|v|$ 的系数变为原来的 $4^{2\theta-1}$ 倍。把每项都用较大倍数估计就给出上界，只保留达到较大倍数的那一坐标就达到上界。因此
$$
\|R\|_{A_{\theta,1}\to A_{\theta,1}}=4^{|1-2\theta|}.
$$
因为 $0<\theta<1$，有 $|1-2\theta|<1$，故真值严格小于定理给出的 $4$。例如 $\theta=1/2$ 时，两坐标的中间权重相同，交换保持范数，真值为 $1$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5。** 这是在 $\mathbb R^2$ 中相容的一对空间。按定义 2.1，任意拆分的第二项形如 $(s,0)$，第一项便是 $(u-s,v)$。相应费用满足
$$
|u-s|+|v|+t|s|
\ge |v|+\min(1,t)(|u-s|+|s|)
\ge |v|+\min(1,t)|u|.
$$
当 $t\ge1$ 时取 $s=0$，当 $t\le1$ 时取 $s=u$，均达到所需下界。因此 $K_A(t,(u,v))=|v|+\min(1,t)|u|$。

若 $v\ne0$，在 $0<t\le1$ 上，$t^{-\theta}K_A(t,(u,v))\ge |v|t^{-\theta}$。这个下界没有有限的上确界，其 $q$ 次幂对 $dt/t$ 的积分在任何有限 $q$ 下都发散。若 $v=0$，则 $(u,0)\in A_0\cap A_1$，由命题 2.4 属于每个所问的中间空间。所以 $A_{\theta,q}=\mathbb R\times\{0\}$。

投影 $P$ 在 $A_0$ 上的算子范数为 $1$，因为 $|v|\le |u|+|v|$，且在 $(0,1)$ 上等号成立。在 $A_1$ 上它恒为零，故该端点界为零。中间空间正是横轴，$P$ 在其上也为零，符合定理 2.5。但和空间是整个 $\mathbb R^2$，而 $P(0,1)=(0,1)\ne0$，所以零界的结论不能推广到和空间。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 因为 $2=(1-1/3)\cdot 1+(1/3)\cdot 4$，且两个端点积分都有限，由命题 3.3，
$$
M_f(2)\le M_f(1)^{2/3}M_f(4)^{1/3}=2.
$$
两个端点积分都为正。由该命题的等号条件，若取等号，则 $f$ 在其非零集合 $E$ 上几乎处处等于常数 $c>0$。此时 $M_f(4)/M_f(1)=c^3=8$，所以 $c=2$。再由 $M_f(1)=c\mu(E)=1$，得 $\mu(E)=1/2$。

反过来，只要 $E\subseteq(0,1)$ 可测且 $\mu(E)=1/2$，$f=2\mathbf{1}_E$ 就满足 $M_f(1)=1$、$M_f(4)=8$，且 $M_f(2)=4\mu(E)=2$。这给出了几乎处处意义下的所有等号函数。取 $E=(0,1/2)$ 即得到一个具体例子，所以最佳上界确实是 $2$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 在这一点上，$\int |f|^p\,d\mu=m$，所以 $\|f\|_{p;\mu}=m^{1/p}$。题中不等式的左边是 $m^{1/2}$，右边是 $m^{1/2+1/6}=m^{2/3}$。因 $0<m<1$，$m^{1/2}>m^{2/3}$，故不等式不成立。

命题 3.6 要求 $1/2=(1-\theta)+\theta/3$，解得 $\theta=3/4$。正确的右边是
$$
\|f\|_{1;\mu}^{1/4}\|f\|_{3;\mu}^{3/4}
=m^{1/4}m^{1/4}=m^{1/2},
$$
正好等于左边。这也符合命题的等号条件：$|f|$ 在非零集合上恒定。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 由 $1/2=(1-\theta)+\theta/4$ 得 $\theta=2/3$。命题 3.8 中端点权的幂分别为 $(1-\theta)2/1=2/3$ 和 $\theta\cdot2/4=1/3$，所以中间权是 $(1,4,0)$。记
$$
I_0=|z_1|+8|z_2|,\qquad I_1=|z_1|^4+|z_2|^4+|z_3|^4.
$$
则范数不等式为
$$
\bigl(|z_1|^2+4|z_2|^2\bigr)^{1/2}\le I_0^{1/3}I_1^{1/6}.
$$

若 $z_1=z_2=0$，则 $I_0=0$，无论 $z_3$ 是什么，两边都为零。其余情形下 $I_0,I_1$ 都为正，命题 3.8 的等号条件要求
$$
\frac{(|z_1|,\,8|z_2|,\,0)}{I_0}
=
\frac{(|z_1|^4,\,|z_2|^4,\,|z_3|^4)}{I_1}.
$$
比较第三个坐标可知 $z_3=0$。若前两个坐标恰有一个非零，两个归一化向量都只在那个坐标上取 $1$，因此取等号。若前两个坐标都非零，比较它们分别得到 $|z_1|^3=I_1/I_0$ 和 $|z_2|^3=8I_1/I_0$，故必须有 $|z_2|=2|z_1|$。反过来，若这个比例成立且 $z_3=0$，右边未归一化的向量就是左边未归一化的向量乘以 $|z_1|^3$，所以也取等号。这些条件只限制绝对值，不限制复数的相位。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 记 $N=\|f\|_{\infty;\mu}$。若 $N=0$，则 $f=0$ 几乎处处，结论成立。若 $0<N<\infty$，对 $p>p_0$，命题 3.6 可用于 $p_0$ 与 $\infty$ 两端。取 $1-\theta=p_0/p$，得到
$$
\|f\|_{p;\mu}\le
\|f\|_{p_0;\mu}^{p_0/p}N^{1-p_0/p}.
$$
这里 $\|f\|_{p_0;\mu}>0$，所以右边趋于 $N$，给出 $\limsup_{p\to\infty}\|f\|_{p;\mu}\le N$。

为得下界，对任意 $0<a<N$，令 $E_a=\{x:|f(x)|>a\}$。若 $\mu(E_a)=0$，则 $a$ 已是几乎处处的上界，与 $a<N$ 矛盾。又因为
$$
a^{p_0}\mu(E_a)\le \int_X |f|^{p_0}\,d\mu<\infty,
$$
所以 $0<\mu(E_a)<\infty$。对任意有限的 $p\ge p_0$，
$$
\|f\|_{p;\mu}\ge a\,\mu(E_a)^{1/p}.
$$
即使左边为无穷，此不等式也成立。右边趋于 $a$，故 $\liminf_{p\to\infty}\|f\|_{p;\mu}\ge a$。若 $N$ 有限，令 $a$ 逼近 $N$，再合并上界；若 $N=+\infty$，则 $a$ 可以任意大，极限就是 $+\infty$。

不能完全去掉有限指数处的假设。例如在 $\mathbb R$ 上用 Lebesgue 测度，取 $f=1$。每个有限 $p\ge1$ 都有 $\|f\|_{p;\mu}=+\infty$，但 $\|f\|_{\infty;\mu}=1$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 对整数 $n\ge2$，令 $f_n=\sqrt n$ 于 $(0,1/n)$，并在其余部分取 $1$。高读数所在的区间有正测度，故 $\|f_n\|_{\infty;\mu}=\sqrt n$。按两段分别积分得到
$$
\|f_n\|_{1;\mu}=1-\frac1n+\frac1{\sqrt n}\ge 1,\qquad
\|f_n\|_{2;\mu}^2=1-\frac1n+\frac1n\,n=2-\frac1n.
$$
因此
$$
\frac{\|f_n\|_{1;\mu}^{1/2}\|f_n\|_{\infty;\mu}^{1/2}}
{\|f_n\|_{2;\mu}}
\ge\frac{n^{1/4}}{\sqrt2}\longrightarrow+\infty.
$$
每个 $f_n$ 都满足两端范数有限，但这个比值不受统一常数控制。

命题 3.6 在 $p_0=1$、$p_1=\infty$、$\theta=1/2$ 时，给的是 $\|f\|_{2;\mu}\le \|f\|_{1;\mu}^{1/2}\|f\|_{\infty;\mu}^{1/2}$。本题否定的是加上统一常数后的反向估计，与该命题并不矛盾。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 对任意拆分 $x=u+v$，有
$$
\|u\|_X+t\alpha\|v\|_X
\ge\min(1,t\alpha)(\|u\|_X+\|v\|_X)
\ge\min(1,t\alpha)\|x\|_X .
$$
把 $x$ 全部交给便宜的一端即可达到，所以 $K_A(t,x)=\min(1,\alpha t)\|x\|_X$。将 $s=\alpha t$ 代入定义 2.3，有限 $q$ 时用 $dt/t=ds/s$，把积分在 $s=1$ 分成两段：
$$
\|x\|_{A_{\theta,q}}^q
=\alpha^{q\theta}\|x\|_X^q
\left(\frac1{q(1-\theta)}+\frac1{q\theta}\right).
$$
所以范数为 $D_{\theta,q}\alpha^\theta\|x\|_X$。对 $q=\infty$，$s^{-\theta}\min(1,s)$ 在 $0<s\le1$ 递增，在 $s\ge1$ 递减，最大值在 $s=1$ 处等于 $1$，同一公式取 $D_{\theta,\infty}=1$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** $P_N$ 线性，且删去坐标只会减少两端的加权绝对值和。它在和空间有定义并分别映两端到自身，由定理 2.5，$\|P_Nx\|_{A_{\theta,q}}\le\|x\|_{A_{\theta,q}}$。

先取 $y\in A_0\cap A_1$。由于两个加权绝对值和都有限，两端的尾和都趋零，故 $P_Ny\to y$ 于交空间的最大值范数。命题 4.1 表明这个收敛也在所有相应的插值范数中成立。对交空间的闭包中的任意 $x$，先选其中一个 $y$ 使 $\|x-y\|_{A_{\theta,q}}$ 小，再利用
$$
\|x-P_Nx\|_{A_{\theta,q}}
\le 2\|x-y\|_{A_{\theta,q}}+\|y-P_Ny\|_{A_{\theta,q}}
$$
令 $N$ 增大，可得收敛。对有限 $q$，这个闭包由定理 4.3 就是整个插值空间。对 $q=\infty$，反过来，若 $P_Nx\to x$ 于插值范数，则因每个 $P_Nx$ 有限支撑，两列权重又都有限，每个 $P_Nx$ 属于交空间，故 $x$ 必在交空间闭包中。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** $x\in\ell^1$。用命题 2.6，在二进价格 $t=2^{-m}$ 且 $m\ge1$ 时，
$$
\phi_x(2^{-m})=\sum_{1\le n\le m}2^{-(m-n)(1-\theta)}n^{-\beta}
 +\sum_{n>m}2^{-(n-m)\theta}n^{-\beta}.
$$
其中 $n=m$ 一项给出下界 $m^{-\beta}$。对 $n>m$，每项中的 $n^{-\beta}\le m^{-\beta}$，后一个几何和给出常数倍的 $m^{-\beta}$。前一个和中，$n\ge m/2$ 时用 $n^{-\beta}\le2^\beta m^{-\beta}$，剩下几何和仍有统一上界；$n<m/2$ 时用 $n^{-\beta}\le1$，几何尾部不超过常数倍的 $2^{-m(1-\theta)/2}$，这也不超过另一常数乘 $m^{-\beta}$。这些常数只依赖 $\theta,\beta$，所以正整数 $m$ 上的读数与 $m^{-\beta}$ 两边可比。

对 $m\le0$，有 $\phi_x(2^{-m})\le2^{m\theta}\|x\|_{\ell^1}$，这段对所有有限 $q$ 都可求和。由命题 4.2，有限 $q$ 的成员条件恰为 $\sum_{m\ge1}m^{-\beta q}<\infty$，也就是 $\beta q>1$。全部读数都有界，所以 $q=\infty$ 时总是成员。$t\uparrow\infty$ 时读数趋零，因 $\phi_x(t)\le t^{-\theta}\|x\|_{\ell^1}$；$t\downarrow0$ 时则按二进比较和刚才的上下界，恰在 $\beta>0$ 时趋于零。由定理 4.3，这恰是上确界范数下可由交空间逼近的条件。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** $A,B$ 的和空间相同。一个 $A$ 的拆分 $x=u+v$（$u\in A_0,v\in A_1$）对应一个 $B$ 的拆分 $x=v+u$，后者在价格 $t$ 的费用是
$$
\|v\|_{A_1}+t\|u\|_{A_0}
=t\bigl(\|u\|_{A_0}+t^{-1}\|v\|_{A_1}\bigr).
$$
这是拆分之间的一一对应，取下确界得到所求等式。特别地，
$$
t^{-(1-\theta)}K_B(t,x)=(t^{-1})^{-\theta}K_A(t^{-1},x).
$$
有限 $q$ 时，在积分中换元 $s=t^{-1}$ 交换两端且 $|dt/t|=|ds/s|$，得到两个范数相等；$q=\infty$ 时由 $t\mapsto t^{-1}$ 遍历全体正数，同样得到相等。因而有限值集合一致，且保留范数。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** $x=0$ 时两端均为零。否则令 $a=\|x\|_{A_0}>0$、$b=\|x\|_{A_1}>0$。由两种把 $x$ 全交给一端的拆分，
$$
K_A(t,x)\le\min(a,tb).
$$
令 $s=tb/a$，则 $t^{-\theta}\min(a,tb)=a^{1-\theta}b^\theta s^{-\theta}\min(1,s)$。后一个函数在 $0<s\le1$ 是 $s^{1-\theta}$，在 $s\ge1$ 是 $s^{-\theta}$，故其 $L^q(ds/s)$ 范数为 $D_{\theta,q}$，上确界为 $D_{\theta,\infty}=1$。所得正是所求不等式。练习 4.1 的两个端点为同一非零 Banach 空间并只差一个正倍数时，所用的 $K$ 上界对每个 $t$ 都取等，最后的常数也取等。因此对一般相容空间对不能把这个倍数减小。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 对 $0\le\lambda<1$，有 $d_f(\lambda)=3$；对 $1\le\lambda<3$，第一原子仍在超水平集内，所以 $d_f(\lambda)=2$；对 $\lambda\ge3$ 则为零。由定义 5.1，$f^*(s)=3$ 当 $0<s<2$；$f^*(s)=1$ 当 $2\le s<3$；当 $s\ge3$ 时为零。应用定理 5.3，
$$
K(t,f)=
\begin{cases}
3t,&0<t\le2,\\
t+4,&2<t\le3,\\
7,&t>3 .
\end{cases}
$$
在 $t=5/2$ 时，截断高度为 $c=1$，故 $v=(1,-1)$、$u=(2,0)$，按两个原子的测度计出的费用为 $4+(5/2)\cdot1=13/2$。若实际选一个测度不超过 $1$ 的集合，最多只能取第二个原子，所以积分最大为 $1$；而 $K(1,f)=3$。两者不同不影响最优截断。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 记 $b=|a|$。当 $b>0$ 时，$f^*(t)=b$ 当 $0<t<m$，在 $t\ge m$ 时为零；若 $a=0$，同一个表达式仍恒为零。由式（5.2），$K(t,f)=b\min(t,m)$。故有限 $q$ 时，
$$
R_{p,q}(f)=b\,m^{1/p}(p/q)^{1/q}.
$$
对插值范数，令 $\theta=1-1/p$，按 $t=m$ 分两段，得到
$$
\begin{aligned}
\int_0^\infty[t^{-\theta}K(t,f)]^q\,\frac{dt}{t}
&=b^q\int_0^m t^{q(1-\theta)}\,\frac{dt}{t}
+b^q m^q\int_m^\infty t^{-q\theta}\,\frac{dt}{t}\\
&=b^q m^{q/p}\frac{1}{q\theta(1-\theta)} .
\end{aligned}
$$
因而该范数为 $b\,m^{1/p}D_{\theta,q}$。当 $q=\infty$，第一个量的本性上确界从 $t<m$ 趋于 $m$ 得到，第二个量在 $t=m$ 处取得最大值；两者均为 $b\,m^{1/p}$，也就都包含 $a=0$ 的零值。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 记 $B=\sup_{\lambda>0}\lambda d_f(\lambda)^{1/p}$。若 $0<\lambda<f^*(t)$，由引理 5.2 得 $t<d_f(\lambda)$，因而 $\lambda t^{1/p}\le B$。固定 $t$，若 $f^*(t)>0$，让 $\lambda$ 上升到 $f^*(t)$（可为无穷）；$f^*(t)=0$ 时不等式自动成立。于是每个 $t$ 都有 $t^{1/p}f^*(t)\le B$，特别地 $R_{p,\infty}(f)\le B$。

反之，若 $\lambda>0$ 且 $d_f(\lambda)>0$，在整个区间 $0<t<d_f(\lambda)$ 都有 $t^{1/p}f^*(t)>\lambda t^{1/p}$。若区间有限，在靠近右端的任一正长度子区间上取本性上确界，随后令其靠近右端，得到 $R_{p,\infty}(f)\ge\lambda d_f(\lambda)^{1/p}$；若区间无限，则让子区间向无穷远移，得到 $R_{p,\infty}(f)=+\infty$。$d_f(\lambda)=0$ 不会给出更大的值。对 $\lambda>0$ 取上确界，即得反向不等式。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 由定理 5.5，$L^{p,q}$ 是同一对空间在固定 $\theta=1-1/p$ 下的实插值空间；第 4.2 节的二进比较给出 $q_0<q_1$ 时的包含。为看出包含严格，取 $\beta=1/q_0$，再取 $L>p\beta$，设
$$
f(s)=s^{-1/p}(1+\log(1/s))^{-\beta}\mathbf1_{(0,e^{-L})}(s),
$$
这里在区间外直接定义为零，不在那里求幂。令 $u=\log(1/s)$，则区间内 $\log f=u/p-\beta\log(1+u)$，它关于 $u$ 的导数为 $1/p-\beta/(1+u)>0$，所以 $f$ 随 $s$ 严格下降。在区间内它连续，且区间外取零。对 $0<t<e^{-L}$，严格下降给出 $d_f(f(t))=t$、而每个 $\lambda<f(t)$ 都满足 $d_f(\lambda)>t$；因此 $f^*(t)=f(t)$。对于 $t\ge e^{-L}$，$f^*(t)=0$。

对有限 $q$，换元 $u=\log(1/t)$ 得
$$
R_{p,q}(f)^q=\int_L^\infty (1+u)^{-\beta q}\,du .
$$
这当且仅当 $\beta q>1$ 有限。$q=q_0$ 时指数恰为 $1$，积分发散，而有限的 $q_1>q_0$ 时收敛。若 $q_1=\infty$，则 $(1+u)^{-\beta}$ 有界。故所构造的 $f$ 在 $L^{p,q_1}$ 内，却不属于 $L^{p,q_0}$。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 写 $g(t)=t^{1/p}f^*(t)$，$G(t)=t^{1/p}f^{**}(t)$。由定理 5.5，$f$ 是相应插值上确界空间的成员，且 $G$ 就是 $t^{-\theta}K(t,f)$。定理 4.3 因而把可逼近性等同于 $G$ 在两个尾端都趋零。因为 $0\le g(t)\le G(t)$，这推出 $g$ 也在两个尾端趋零。

反过来，由 $g$ 的本性上确界有限且 $f^*$ 单调，$g$ 有逐点的统一上界：对任意 $t$ 选 $s<t$ 且 $s\uparrow t$，避开本性上确界的零测例外，有 $g(t)\le(t/s)^{1/p}g(s)$，取极限即可。若 $g$ 在两个尾端都趋零，则对每个 $0<u<1$，$g(tu)$ 在对应尾端趋零。由
$$
G(t)=\int_0^1u^{-1/p}g(tu)\,du
$$
和 $u^{-1/p}$ 的可积性，支配收敛得到 $G$ 在两个尾端都趋零。这就完成了充要性的证明。

对题给函数，若 $0<\lambda<1$，则 $d_f(\lambda)=\lambda^{-p}-1$，当 $\lambda\ge1$ 时则为零。于是 $f^*(t)=(1+t)^{-1/p}$，$g(t)=(t/(1+t))^{1/p}$。它有界且在小刻度趋于零，但在大刻度趋于 $1$，因此 $f\in L^{p,\infty}$ 却不能以所要求的范数由交空间逼近。

</div>

<div data-mb-solution="ch05-ex06-answer" data-mb-for="ch05-ex06">

**练习 5.6 题解。** 这里 $\delta=1/2$，所以 $s=t^2=2$。递减重排在 $(0,1)$ 上等于 $4$，在 $[1,4)$ 上等于 $1$，此后为零。于是
$$
A_f(2)=5,\qquad B_f(2)=\sqrt2,\qquad A_f(2)+tB_f(2)=7.
$$
原空间没有测度为 $2$ 的可测子集，但可以用高度 $c=f^*(2)=1$ 削顶。取 $u=(3,0)$、$v=(1,1)$，则 $\|u\|_1=3$、$\|v\|_2=2$，费用为 $3+2\sqrt2$。

为求精确值，取测试函数 $\phi=(1,1/\sqrt3)$。带原子测度计算得 $\|\phi\|_\infty=1$、$\|\phi\|_2=\sqrt2$，故对所有 $f=u+v$，
$$
4+\sqrt3=\int f\phi\,d\mu
\le\|u\|_1+\sqrt2\,\|v\|_2 .
$$
取 $v=(\sqrt3,1)$、$u=(4-\sqrt3,0)$ 时，$\|v\|_2=\sqrt6$，费用正好是 $4+\sqrt3$，故这就是 $K(\sqrt2,f)$。头尾公式给出等价估计。本题的最优拆分要把第一原子的高度削至 $\sqrt3$。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 取 $a=1,p=2,b=4,A=1,B=2$。两个分子是 $2\lambda^{-1}$ 和 $4^4\lambda^2$，令其相等得 $\lambda^3=2^{-7}$，即 $\lambda=2^{-7/3}$。指数式 $1/2=(1-\theta)+\theta/4$ 给出 $\theta=2/3$。代入（6.3），两个积分因子相加是 $2/(2-1)+2/(4-2)=3$，故
$$
\|Tf\|_2\le 2^{5/3}\sqrt3\,\|f\|_2.
$$
在（6.5）直接代入 $\lambda$ 也得同一结果：两个分子都为 $2^{10/3}$，合并积分因子后再开平方。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 单点上 $\|f\|_{L^r}=|f|$ 对所有 $r$ 成立。若 $f\ne0$，则
$$
d_{Tf}(t)=\min\{1, (|f|/t)^s\},\qquad t>0;
$$
$f=0$ 时则恒为零。所以弱型 $(s,s)$ 常数为 $1$。但 $\int_0^1 |Tf|^s=|f|^s\int_0^1 y^{-1}dy=\infty$，不能有强型。若 $b>s$，在 $t\ge|f|$ 上 $t\,d_{Tf}(t)^{1/b}=|f|^{s/b} t^{1-s/b}$，随 $t\to\infty$ 发散，因而也没有弱型 $(b,b)$。这说明缺少第二端点时，不能在第一个弱端点直接取得强型结论。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 计算 $(0,x)\cap(a,b)$ 的长度，得到
$$
Hf(x)=\begin{cases}
0,&0<x\le a,\\
1-a/x,&a<x<b,\\
(b-a)/x,&x\ge b.
\end{cases}
$$
它在 $x=b$ 的值最大，是 $(b-a)/b$。当 $0<t<(b-a)/b$，大于 $t$ 恰要求 $a/(1-t)<x<(b-a)/t$（端点不影响测度），故
$$
d_{Hf}(t)=\frac{b-a}{t}-\frac{a}{1-t}.
$$
$t\ge(b-a)/b$ 时高度分布为零。因此 $t\,d_{Hf}(t)=b-a-at/(1-t)$ 在正值区小于 $b-a$，但当 $t\downarrow0$ 时趋于 $b-a=\|f\|_1$。弱型常数至少是 $1$，而第 6.4 节已证 $1$ 可取。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 取输入截断高度 $\lambda t=(\eta/B)t$，使 $T f_{\le t}$ 的上界恰为 $\eta t$。如果 $Tf>t$，则 $T f_{>t}>(1-\eta)t$。因此对（6.4）第一项，应以 $(A/(1-\eta))^a$ 取代 $(2A)^a$。同样换序给出
$$
\|Tf\|_p^p\le
\frac{p}{p-a} A^a B^{p-a}
(1-\eta)^{-a}\eta^{-(p-a)}\|f\|_p^p .
$$
与 $\eta$ 有关因子的对数导数为 $a/(1-\eta)-(p-a)/\eta$，在 $\eta=(p-a)/p$ 由负转正，且两端原因子均发散，所以此点给最小值。最小的因子是 $(p/a)^a[p/(p-a)]^{p-a}$。当 $p=2a$ 时最佳分配是 $\eta=1/2$；其他指数未必适合平分输出阈值。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 有 $\|f_R\|_2^2=\log R$。在 $x\le1$ 没有输入；在 $1<x<R$ 有 $Hf_R(x)=2(\sqrt x-1)/x$；在 $x\ge R$ 有 $Hf_R(x)=2(\sqrt R-1)/x$。于是
$$
\begin{aligned}
\int_1^R (Hf_R)^2\,dx
 &=4\bigl(\log R-3+4R^{-1/2}-R^{-1}\bigr),\\
\int_R^\infty (Hf_R)^2\,dx
 &=4\bigl(1-2R^{-1/2}+R^{-1}\bigr).
\end{aligned}
$$
相加得 $4(\log R-2+2R^{-1/2})$。除以 $\|f_R\|_2^2$ 再开平方，极限为 $2$，等于（6.7）在 $p=2$ 的上界。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 当 $z=iy$，$\sin\pi z=\mathrm i\sinh(\pi y)$；当 $z=1+iy$，$\sin\pi z=-\mathrm i\sinh(\pi y)$。二者的实部均为零，故 $|F|=1$。而在 $z=1/2$，$|F(z)|=e>1$。更一般地，在 $z=1/2+iy$ 上 $\sin\pi z=\cosh(\pi y)$，所以 $|F|=\exp(\cosh(\pi y))$ 无界。函数解析且连续，失效的正是闭条带中的有界性，无法像引理 7.1 那样把有限矩形的两条水平边压到模不超过 $1$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 由三角不等式，$\|Tf\|_{\ell^\infty}\le(|f_0|+|f_1|)/2=\|f\|_{L^1}$。由复数的平行四边形恒等式，
$$
\|Tf\|_{\ell^2}^2
=\frac{|f_0+f_1|^2+|f_0-f_1|^2}{4}
=\frac{|f_0|^2+|f_1|^2}{2}=\|f\|_{L^2}^2 .
$$
两端常数均为 $1$，取 $\theta=1/2$ 得 $1/p_\theta=3/4$、$1/q_\theta=1/4$，所以所求界成立。取 $f=(1,0)$，输入范数为 $(1/2)^{3/4}$，输出是 $(1/2,1/2)$，$\ell^4$ 范数也为 $2^{-3/4}$，确实取等。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 输出范数恒为 $3|I_f|$。由 Hölder 不等式，$L^1$ 端点的上界为 $3\|2x\|_\infty=6$；取 $f_\varepsilon=\varepsilon^{-1}\mathbf1_{(1-\varepsilon,1)}$，其 $L^1$ 范数为 $1$，而 $I_{f_\varepsilon}=2-\varepsilon$，故上界不可降低。$L^\infty$ 端点为 $3\|2x\|_1=3$，取 $f=1$ 达到。以 $\theta=1/2$ 插值得 $L^2\to\ell^1$ 的范数至多 $\sqrt{6\cdot3}=3\sqrt2$。直接用 Cauchy–Schwarz，则有
$$
\|T\|_{L^2\to\ell^1}
=3\left(\int_0^1(2x)^2\,dx\right)^{1/2}
=2\sqrt3 .
$$
取 $f$ 与 $2x$ 成正比即可取等，故直接计算的上界准确且比 $3\sqrt2$ 小。几何插值给得出普遍界，却没有承诺端点之间的范数曲线恰好是一条直线。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 记 $\mu$ 为圆周上的归一化测度，则 $k\ge0,\int k\,d\mu=1$。由平移保持 $\mu$，Tonelli 给出
$$
\int_{\mathbb T}|Tf(x)|\,d\mu(x)
\le\int_{\mathbb T}k(y)\int_{\mathbb T}|f(x-y)|\,d\mu(x)\,d\mu(y)=\|f\|_1.
$$
逐点用 $|f|\le\|f\|_\infty$ 得另一端 $\|Tf\|_\infty\le\|f\|_\infty$。定理 7.2 对每个 $1<p<\infty$ 给出 $\|T\|_{L^p\to L^p}\le1$；核有界且圆周测度有限，近似在 $L^p$ 收敛也在 $L^1$ 收敛，卷积输出由 $\|k\|_\infty$ 控制而一致收敛，故延拓与题中算式一致。取常数 $f=1$ 时 $Tf=1$，两范数同为 $1$，所以上界达到。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 对有限支撑系数，由三角不等式有 $\|Sa\|_{L^\infty}\le\sum_k|a_k|=\|a\|_{\ell^1}$。指数函数正交使 $\|Sa\|_2^2=\sum_k|a_k|^2$。对 $(p_0,q_0)=(1,\infty)$、$(p_1,q_1)=(2,2)$ 使用定理 7.2，得 $\|Sa\|_{p'}\le\|a\|_{\ell^p}$。给定 $a\in\ell^p$，将它截断到有限指标集，截断在 $\ell^p$ 收敛，故输出在 $L^{p'}$ 中是 Cauchy 列，极限定义了延拓，且与穷尽指标的次序无关。$p=1$ 时绝对可和使指数级数一致收敛；对 $1<p\le2$，这里的方法本身只给范数收敛，不能把它直接改成整个截断列处处收敛的断言。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 两个 $a_j$ 都为 $1$，而 $b_j=t^2w_1(j)$ 分别是 $1/4,4$。所以 $u=(3/5,16/5)$、$v=(12/5,4/5)$。将权系数 $a_jb_j/(a_j+b_j)$ 乘上对应坐标绝对值的平方，得 $K_2^2=(1/5)\cdot9+(4/5)\cdot16=73/5$。这里最小化的是二项费用的平方和，不是两个费用的普通和；两种方法由不等式比较，不能从本题推出普通 $K$ 的取等者。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 对 $H_0,H_2$，参数 $\theta$ 给权重 $(1+j^2)^{2\theta}$。第一次得到 $s=1/2$ 和 $s=3/2$。两者间再作参数 $3/10$ 的插值，幂次变为 $(7/10)(1/2)+(3/10)(3/2)=4/5$。每一次都使用定理 8.2 的二次方法并除以相应的 $C_\theta$，才得到同这一加权平方和的等距；若使用普通 $K$ 费用，结论是同空间、等价范数。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 式 (8.3) 给出的平方和为 $\sum_{j\ge1}j^{2a\theta-2p}$。幂级数型求和收敛恰当指数严格小于 $-1$，故充要条件是 $p>1/2+a\theta$。选 $p=1/2+a$，因 $0<\theta<1$，它满足中间条件；但在端点 $H_1$ 的平方和是 $\sum_j j^{-1}$，发散。因此实际增加了端点没有包含的序列。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 恒等映射在两个端点上的倍率分别由权重最大的坐标给出，都等于 $2$：第一端在第一坐标取到，第二端在第二坐标取到。$\theta=1/2$ 时定义域仍是普通平方和，目标权重为 $(\sqrt{4\cdot1},\sqrt{1\cdot4})=(2,2)$，故精确算子范数是 $\sqrt2$。几何上界是 $2^{1/2}2^{1/2}=2$，严格大于真值。这里两端的最大倍率不发生在同一坐标，所以乘了两个不能同时取到的上界。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 在 $C_\theta^2$ 的积分中用 $s=1/u$，被积量变为 $u^{2\theta-1}/(1+u^2)\,du$（交换上下限），恰是 $C_{1-\theta}^2$。当 $0<\theta\le1/2$ 时，$s\le1$ 的积分一致有界。$s\ge1$ 时，原被积量可写为
$$
s^{-1-2\theta}-\frac{s^{-1-2\theta}}{1+s^2},
$$
第二项绝对积分不超过 $\int_1^\infty s^{-3}\,ds=1/2$，第一项积分为 $1/(2\theta)$。于是 $C_\theta^2=1/(2\theta)+O(1)$。对只含一个非零坐标的 $x$，式 (8.3) 的归一化范数会趋向它的 $H_0$ 范数，但未归一化的范数还要乘趋于无穷的 $C_\theta$。在 $\theta=0$ 直接积分时，任一非零坐标使 $K_2(t,x)$ 在大 $t$ 有正下界，积分同样发散。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 记 $\lambda=\lambda_j$、$s=t\lambda$。由式 (8.2)，
$$
t^{-\theta}K_2(t,x)=|x_j|\sqrt{w_0(j)}\,\lambda^\theta \frac{s^{1-\theta}}{\sqrt{1+s^2}}.
$$
最后的函数在正半轴两端均趋零，其对数导数是 $(1-\theta)/s-s/(1+s^2)$。该导数在 $s^2=(1-\theta)/\theta$ 前为正、之后为负，故最大值在 $t=\lambda^{-1}\sqrt{(1-\theta)/\theta}$ 取得。代回得
$$
|x_j|\,w_0(j)^{(1-\theta)/2}w_1(j)^{\theta/2}
(1-\theta)^{(1-\theta)/2}\theta^{\theta/2}.
$$
若 $x_j=0$ 则函数恒为零，所有 $t$ 均取到零值。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 对有限 $q_1$，取 $p=(q_0^{-1}+q_1^{-1})/2$；对 $q_1=\infty$，取 $p=0$。定义 $\widehat f(2^m)=2^{-\theta m}(m+1)^{-p}$（$m\ge1$），其余为零。对应箱幅为 $(m+1)^{-p}$。对有限 $q_1$，$pq_1>1$ 且 $pq_0<1$，故属于较大 $q$ 的空间却不属于较小者；$q_1=\infty$ 时箱幅全为 $1$，结论也成立。任意箱幅序列 $a\in\ell^{q_0}$ 有 $\sup|a_m|\le\|a\|_{q_0}$；若 $q_1<\infty$，则 $\sum|a_m|^{q_1}\le(\sup|a_m|)^{q_1-q_0}\sum|a_m|^{q_0}$，故 $\|a\|_{q_1}\le\|a\|_{q_0}$。对 $q_1=\infty$ 用前一个上确界估计，这证明连续包含。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 每个箱有限，故前 $N$ 箱的投影 $P_N f$ 是三角多项式，投影误差恰由 $N$ 之后的箱幅组成。对有限 $q$，尾部的 $\ell^q$ 范数趋零，所以稠密。对 $q=\infty$，若箱幅趋零，投影误差同样趋零。反过来，若有三角多项式在该范数下任意逼近 $f$，每个多项式只有有限个非零箱；在这些箱之后，$f$ 的箱幅直接受该次逼近误差控制。由于误差任意小，箱幅必趋零。

反例可在 $m\ge1$ 时取 $\widehat f(\pm2^m)=2^{-sm}/\sqrt2$，其他系数为零。这个实对称系数列的每个正编号箱幅都为 $1$，故属于 $B^s_{2,\infty}$ 却不在闭包中；当 $s>0$ 时它还是一个实际的平方可积信号。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** $\widehat{\partial_x f}(j)=ij\widehat f(j)$，第 $m$ 箱有 $|j|\le\langle j\rangle<2^{m+1}$，故导数在 $B^{s-1}_{2,q}$ 的每个箱幅都至多是原幅的 $2$ 倍，取 $\ell^q$ 得正向估计。若 $\widehat f(0)=0$，对余下的 $j\ne0$，$|j|/\langle j\rangle\ge1/\sqrt2$，又 $\langle j\rangle\ge2^m$。因此新箱幅至少为原来 $1/\sqrt2$，取 $\ell^q$ 得反向估计。若允许非零常数，其导数为零而原范数非零，所以反向估计不可能在全空间成立。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 频率 $2^m$ 的 $\langle 2^m\rangle$ 落在第 $m$ 箱。只有一个非零系数，$B^s_{2,q}$ 范数恰为 $2^{sm}$，与 $q$ 无关。热流在时间 $t_m$ 上将该系数乘 $e^{-t_m 2^{2m}}=e^{-1}$，所以
$$
\frac{\|E_{t_m}f_m\|_{B^{s+a}_{2,q}}}{\|f_m\|_{B^s_{2,q}}}
=e^{-1}2^{am}=e^{-1}t_m^{-a/2}.
$$
若有统一界 $C t^{-b}$ 且 $b<a/2$，代入这些测试函数将迫使 $C\ge e^{-1}t_m^{-(a/2-b)}\to\infty$，矛盾。因此一般不能改好这个时间幂次。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 题解。** $1/p=(1+1/2)/2=3/4$，$1/q=(1/2+1/8)/2=5/16$，所以 $p=4/3$、$q=16/5$。式 (10.3) 给
$$
\gamma=\frac{16/5}{4/3}\frac{1/2-1/8}{1-1/2}
=\frac{12}{5}\cdot\frac34=\frac95.
$$
因此这里输入截断所跟随的是输出阈值的 $9/5$ 次幂，不是输出阈值本身。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 题解。** 若 $\gamma=1$，(10.3) 的第一重等式给 $q/q_0=p/p_0$，第二重给 $q/q_1=p/p_1$，因此两端比例都等于 $q/p$。反过来，若两端比例同为 $v>0$，倒数插值也给 $q=vp$ 且 $1/q_0-1/q_1=(1/p_0-1/p_1)/v$，代入即有 $\gamma=1$。对角设定 $q_0=p_0,q_1=p_1$ 的共同比例为一，当然包含在内。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 题解。** 两个未开根的因子平衡条件是 $c^{(q_1-q_0)/\gamma}=A_0^{q_0}/A_1^{q_1}=2^2/8^8=2^{-22}$，而 $(q_1-q_0)/\gamma=6/(9/5)=10/3$。所以 $c=2^{-33/5}$。开 $q$ 次根以后，保留的端点常数是 $A_0^{1-\theta}A_1^\theta=\sqrt{2\cdot8}=4$；还应乘 (10.4) 中仅依赖指数的因子。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 题解。** 中间输出 $q=16/5$。因为概率区间上 $\left|\int f\right|\le\|f\|_{4/3}$，且 $f\equiv1$ 取等，强型范数就是
$$
\left(\int_0^1 y^{-(16/5)/8}\,dy\right)^{5/16}
=(5/3)^{5/16}.
$$
上端输出的 $8$ 次方积分是 $\int_0^1y^{-1}\,dy=\infty$，所以对常数输入就没有强 $L^8$ 界。但对 $\lambda\ge1$，$\lambda^8\nu\{y^{-1/8}>\lambda\}=1$，对 $0<\lambda<1$ 则不超过一，弱型界为一。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 题解。** 若错取 $\gamma=1$，高值积分的幂次是 $p_0+(q-q_0)p_0/q_0=8/5$，低值积分的幂次是 $p_1+(q-q_1)p_1/q_1=4/5$，都不是 $p=4/3$。令 $f(x)=x^{-2/3}$ 于 $0<x<1$，$f(x)=x^{-1}$ 于 $x\ge1$。其 $4/3$ 次方在两段分别为 $x^{-8/9}$、$x^{-4/3}$，都可积。可是 $8/5$ 次方在零附近是 $x^{-16/15}$，$4/5$ 次方在远处是 $x^{-4/5}$，前者与后者都不可积。这个例子否定的是错误幂次的尾积分推导，不是否定正确指数下的插值结论。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** 令 $t=uv$，函数即 $J u^{-a}v^{-a}\min(1,v)$。对 $r<\infty$，在 $(0,1)$、$(1,\infty)$ 两段分别积入 $dv/v$，范数等于
$$
J u^{-a}\left(\frac1{r(1-a)}+\frac1{ra}\right)^{1/r}.
$$
由于 $0<a<1$，低价端指数 $1-a$ 为正、高价端指数 $-a$ 为负。对 $r=\infty$，两段最大值都在 $v=1$，故范数为 $J u^{-a}$。令 $u=2^j,J=6K_j,a=\theta_i$ 可应用到 (11.4)。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** $\theta=(2/3)(1/5)+(1/3)(4/5)=2/5$，$d=3/5$，所以 $s_m=2^{3m/5}$。当 $j\le m$ 时系数是 $(2^{-1/5})^{m-j}$，当 $j>m$ 时是 $(2^{-2/5})^{j-m}$。前半边包含指数零，后半边从指数一开始，因此核的 $\ell^1$ 范数是
$$
\frac1{1-2^{-1/5}}+\frac{2^{-2/5}}{1-2^{-2/5}} .
$$
把指数零算了两次会多出一项。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** 由 $K(s)\ge K(s_m)$、$s\le bs_m$，有下界 $b^{-\eta}s_m^{-\eta}K(s_m)$；由 $K(s)/s\le K(s_m)/s_m$，有上界
$s^{1-\eta}K(s_m)/s_m\le b^{1-\eta}s_m^{-\eta}K(s_m)$。对 $q<\infty$ 逐区间积分，每个区间的 $ds/s$ 测度恰为 $\log b$；于是连续范数落在离散范数乘 $(\log b)^{1/q}b^{-\eta}$ 和 $(\log b)^{1/q}b^{1-\eta}$ 之间。$q=\infty$ 时直接在所有区间取上确界，毋须乘对数因子。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** 由三角不等式，任意一维拆分的费用至少是 $\min(a,tb)|x|$，全放在较便宜的一边取等。用练习 11.1 得
$$
\|x\|_{\theta,2}
=c_\theta a^{1-\theta}b^\theta|x|,\qquad
c_\theta=(2\theta(1-\theta))^{-1/2}.
$$
在内层，$c_{1/4}=c_{3/4}=\sqrt{8/3}$。外层用同一公式、$\eta=1/2$，两套权做几何平均，得到二次范数 $\sqrt2\,\sqrt{8/3}\,a^{1/2}b^{1/2}|x|$。直接从原对作 $\theta=1/2$ 只得到 $\sqrt2\,a^{1/2}b^{1/2}|x|$。二者之比为 $\sqrt{8/3}$，所以集合与范数等价不等于数值完全相等。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 取 $x_j=2^{-ja}$，它在 $X_0$ 中。由逐坐标的二次 $K$ 泛函计算，
$$
K_2(2^{-m},x)^2
=\sum_{j\ge0}2^{-2ja}\frac{2^{2(j-m)}}{1+2^{2(j-m)}}.
$$
$j=m$ 项是 $2^{-2ma}/2$，给下界；将 $j\le m$ 部分用 $2^{-2m}\sum_{j\le m}2^{2j(1-a)}$ 控制，$j>m$ 部分用 $\sum_{j>m}2^{-2ja}$ 控制，两项都不超过常数乘 $2^{-2ma}$。第八章给 $K_2\le K_X\le\sqrt2 K_2$，所以 $2^{ma}K_X(2^{-m},x)$ 对 $m\ge0$ 上下有正有界常数。$t\ge1$ 时 $t^{-a}K_X(t,x)\le\|x\|_{X_0}$。由第四章采样，$x\in(X_0,X_1)_{a,\infty}$，却不属于 $(X_0,X_1)_{a,1}$。记这个弱累加空间为 $A$；因 $K(t,x;A,A)=\min(1,t)\|x\|_A$，任意 $0<\eta<1$ 都有 $(A,A)_{\eta,1}=A$。这明确否定了把等端点也套进 (11.1) 并强行换成外层累加指标一的做法。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解答 12.1。** 记 $\alpha_{\min}=\min(\alpha_0,\alpha_1)$。任意 $a=a_0+a_1$ 都满足 $\alpha_0|a_0|+\alpha_1|a_1|\ge\alpha_{\min}(|a_0|+|a_1|)\ge\alpha_{\min}|a|$。将 $a$ 全部放到权重较小的一端取等，故和范数为 $\alpha_{\min}|a|$。插值范数的权重为 $\alpha_0^{1-\theta}\alpha_1^\theta$；当两权重不同且 $0<\theta<1$ 时，这严格介于两个权重之间。除 $a=0$ 外，它大于和范数。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解答 12.2。** 在共同嵌入下，$A_\Sigma=A$，和范数等于原范数：三角不等式给下界，拆分 $a=a+0$ 给反向。对每个 $a\in A$，常值路径 $F(z)=a$ 的边界代价为 $\|a\|_A$，所以插值空间包含 $A$ 且范数不大于原范数。反过来，由 (12.2)，所有命中 $a$ 的路径的代价都至少是 $\|a\|_\Sigma=\|a\|_A$。因而是同一个空间，且等距。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解答 12.3。** 取 $F(z)=a(1/4)^{z-1/3}$。在左侧边界代价是 $2\cdot4^{1/3}|a|$；右侧是 $8\cdot4^{-2/3}|a|$。二者同为 $2^{5/3}|a|$。若另一条路径代价为 $C$，其标量模在左、右各不超过 $C/2,C/8$；用三线引理得到 $|a|\le C/(2^{2/3}8^{1/3})$，故没有更便宜的路径。所求范数为 $2^{5/3}|a|$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解答 12.4。** 将第一坐标投影 $P_1$ 看成映到相同的两个 $\mathbb C$ 端点。它在源两端点的范数为 $1,0$，所以由 (12.3) 在中间空间上为零。第二坐标投影 $P_2$ 的端点范数为 $0,1$，同样为零。中间空间的每个向量因而两个坐标都为零；零本身可由零路径命中，故中间空间正是 $\{0\}$。和空间则是整个 $\mathbb C^2$，其范数为 $|a_1|+|a_2|$，因为沿两条轴的拆分唯一。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解答 12.5。** 对 $a\ne0$，令 $\alpha_j=\|a\|_{A_j}>0$。取 $F(z)=(\alpha_0/\alpha_1)^{z-\theta}a$。由于 $a$ 同时在两端，路径允许，而且两条边界的范数都等于 $\alpha_0^{1-\theta}\alpha_1^\theta$。它在 $\theta$ 命中 $a$，由下确界定义给出上界。若 $a=0$，直接用零路径，不必定义两个零范数之比。

</div>

<div data-mb-solution="ch12-ex06-answer" data-mb-for="ch12-ex06">

**解答 12.6。** 由（12.4）和插值范数的定义，在该式右端用 $L|t|^\alpha$ 并代入 $t=\varepsilon u$，得到
$$
\|H_\varepsilon(\theta)-H(\theta)\|_\theta
\le\|H_\varepsilon-H\|_{\mathcal F}
\le \frac{L\varepsilon^\alpha}{\sqrt\pi}
      \int_{\mathbb R}e^{-u^2}|u|^\alpha\,du .
$$
当 $\alpha=1$ 时，积分为 $2\int_0^\infty e^{-u^2}u\,du=1$，所求上界为 $L\varepsilon/\sqrt\pi$。

（12.5）的指数模为 $e^{(j-\theta)^2/\varepsilon^2}e^{-t^2/\varepsilon^2}$。第二个因子经原高斯常数归一化后积分为一，因此
$$
\|H_\varepsilon(\theta)\|_{A_j}
\le e^{(j-\theta)^2/\varepsilon^2}
       \sup_{y\in\mathbb R}\|H(j+iy)\|_{A_j},\qquad j=0,1 .
$$
减小 $\varepsilon$ 会改进插值范数的误差上界，同时放宽本构造给出的两个端点上界。

</div>

[返回第十二章习题](12_calderon_strip_interpolation_spaces.md#习题)

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解答 13.1。** $1/p_\theta=(1/2)(1/2+1/4)=3/8$，所以 $p_\theta=8/3$。坐标乘子权重为 $(\sqrt{2\cdot8},\sqrt{(1/2)\cdot2})=(4,1)$。因此带权后的向量是 $(4,2)$，其精确中间范数为 $(4^{8/3}+2^{8/3})^{3/8}$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解答 13.2。** 中间刻度为 $(3/4)\cdot0+(1/4)\cdot4=1$，且指数仍为 $2$。所给向量的范数平方为 $(1+1^2)|1|^2+(1+2^2)|2|^2=2+20=22$，因此中间范数是 $\sqrt{22}$。不能把两个端点范数直接取平均代替这项逐频率的计算。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解答 13.3。** Hölder 给出左侧的上界 $\|u\|_{p,E}$。若这一范数为 $D>0$，令
$$
y_n=\frac{\overline{u_n}}{|u_n|}\frac{|u_n|^{p-1}}{D^{p-1}}
$$
于非零坐标，其余取零。因 $(p-1)q=p$，有 $\|y\|_q=1$，且 $\sum u_n y_n=\sum |u_n|^p/D^{p-1}=D$。若 $D=0$，两侧都为零。对任意无限序列，如果同一个常数控制所有有限支撑的测试，则每个有限截断的 $p$ 次方和都不超过该常数的 $p$ 次方。令截断增大即可得全序列的同一范数界，这正是下界证明中的步骤。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解答 13.4。** 中间权重是 $(4^{1-\theta},4^\theta)$。恒等映射在无权与此带权的 $\ell^2$ 之间，范数不超过两个权重的最大值，并在相应坐标的单位向量上取到。因此精确范数为 $4^{\max(1-\theta,\theta)}$。而只用端点范数的 (12.3) 给 $4^{1-\theta}4^\theta=4$。对任何 $0<\theta<1$，最大指数小于一，故两者严格分开；在边界的两个原端点才相同。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解答 13.5。** 正确的中间权重是几何平均 $v_\theta(n)=n$，故 $v_\theta(n)x_n=1/n$，平方和有限。右端点却给 $v_1(n)x_n=1$，平方和发散。若错误地取算术平均 $(1+n^2)/2$ 为乘子，所得坐标为 $(1+n^{-2})/2\ge1/2$，同样不平方可和。这不仅改变数值，还把属于中间空间的序列排除了。

</div>

<div data-mb-solution="ch13-ex06-answer" data-mb-for="ch13-ex06">

**解答 13.6。** 中间指数为 $2$，乘子为 $v_\theta=(\sqrt2,2)$，所以由定理 13.2，
$$
\|f\|_\theta=\left(\tfrac12\cdot2+\tfrac12\cdot4\right)^{1/2}=\sqrt3.
$$
令 $g=v_\theta/\sqrt3$，则 $\int_0^1 g^2\,dx=1$。在两个半区间上用各自的正底幂定义
$$
F(z,x)=\sqrt3\,g(x)^{2(1-z)}v_0(x)^{z-1}v_1(x)^{-z}.
$$
这是有限个区间指示函数与标量全纯函数的线性组合，条带路径在两端范数下连续且有界。它在 $z=1/2$ 的值为 $\sqrt3\,g/v_\theta=1$。第一条边界乘 $v_0$ 后的模为 $\sqrt3\,g^2$，故 $L^1$ 代价为 $\sqrt3$。第二条边界乘 $v_1$ 后的模恒为 $\sqrt3$，故 $L^\infty$ 代价也为 $\sqrt3$。

</div>

<div data-mb-solution="ch13-ex07-answer" data-mb-for="ch13-ex07">

**解答 13.7。** 在右端点，$2^n|x_n|=2^{(1-\theta)n}/n$ 趋于无穷，所以该范数为无穷。中间权重下 $2^{\theta n}|x_n|=1/n\to0$，由式（13.5）属于中间空间且 $\|x\|_\theta=1$。令 $x^{(N)}$ 保留前 $N$ 项，则其余坐标的加权模为 $1/n$（$n>N$），故 $\|x-x^{(N)}\|_\theta=1/(N+1)$。

</div>

[返回第十三章习题](13_complex_interpolation_of_weighted_sequences.md#习题)


## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** $X$ 只有一个非零奇异值 $\sqrt{3^2+4^2}=5$，故所有 Schatten 范数都是 $5$。令
$$
Y=\begin{pmatrix}3/5&4/5\\0&0\end{pmatrix}.
$$
该矩阵也只有一个非零奇异值，且等于一；所以 $\|Y\|_q=1$ 对所有 $q$ 成立。直接乘算 $\operatorname{Tr}(XY)=3\cdot3/5+4\cdot4/5=5$，故同一 $Y$ 对所有指数都取等。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** $1/p_\theta=3/4$，所以 $p_\theta=4/3$。奇异值为 $8,1,0$，得到精确范数 $(8^{4/3}+1)^{3/4}=17^{3/4}$。两个端点范数为 $9,8$，几何平均为 $9^{3/4}8^{1/4}=18^{3/4}$，略大于真正的中间范数。那个上界用的是始终承载同一个矩阵的标量路径；允许逐奇异值调整路径，可以降到较小的精确代价。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 所有非零奇异值都为一，共有 $r$ 个。令 $L(z)=(1-z)/p_0+z/p_1$，取 $G(z)=r^{1/p_\theta-L(z)}X$，在 $\theta$ 处的标量为一。第 $j$ 条边界的标量模为 $r^{1/p_\theta-1/p_j}$，乘上 $\|X\|_{p_j}=r^{1/p_j}$ 正好为 $r^{1/p_\theta}$，其中 $p_j=\infty$ 也按 $1/p_j=0$。由定理 14.2，此代价即精确的中间范数。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 令 $D_\varepsilon$ 为对角条目独立取 $\pm1$ 的符号矩阵。项 $(D_\varepsilon XD_\varepsilon)_{ij}=\varepsilon_i\varepsilon_j X_{ij}$ 的平均在 $i=j$ 时等于 $X_{ii}$，其余为零。因此保留对角的操作是 $2^d$ 个酉共轭的平均，每一项都保持奇异值；三角不等式给收缩。$p=2$ 时，舍弃各非对角元素正好在范数平方中减去 $\sum_{i\ne j}|X_{ij}|^2$，所以仅在已是对角矩阵时取等。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 若 $X=U\Sigma V^*$，则 $X^{\mathsf T}=\overline V\Sigma U^{\mathsf T}$，仍是相同奇异值的分解，因为 $\overline V,\overline U$ 均为酉矩阵。又有 $X^*=V\Sigma U^*$，奇异值同样不变。转置满足 $(iX)^{\mathsf T}=iX^{\mathsf T}$，是复线性；而 $(iX)^*=-iX^*$，是共轭线性，直接作用在解析路径上不一定仍解析。所以第十二章的复线性结论只能直接用于前者；后者在此题是靠奇异值分解单独证明的。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 奇异值是 $j^{-1}$，其有限截断在算子范数下逼近 $X$，故 $X$ 紧。$\sum_{j\ge1}j^{-p}$ 由积分比较在且只在 $p>1$ 时有限。因此对 $\theta\in(0,1)$，相应中间指数 $p_\theta=1/(1-\theta)>1$，由定理 15.3 可知 $X$ 在所有这些真正的中间空间里，却不在 $S_1$ 端点。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 在任意 $m$ 维子空间压缩恒等算子，得到 $m$ 阶单位矩阵；它有 $m$ 个奇异值为一。压缩在两端收缩，故若原算子属于插值空间，其插值范数须不小于这个单位矩阵的精确中间范数 $m^{1/p_\theta}=m^{(1-\theta)/2}$，这里用了定理 14.2。右端随 $m$ 发散，矛盾。证明未预先使用恒等算子不是紧算子。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 奇异值按次序是 $2^{-j}$。用（15.1）在 $j=m+1$ 给最佳算子范数误差 $2^{-(m+1)}$，由保留前 $m$ 项取到。该截断的 $S_p$ 误差是
$$
\left(\sum_{j=m+1}^\infty2^{-jp}\right)^{1/p}
=2^{-(m+1)}(1-2^{-p})^{-1/p}.
$$
算子范数只看尾部最强的方向，有限 $p$ 还把其余方向计入。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** $XBe_j=(j+1)^{-1}e_{j+1}$，而 $BXe_j=j^{-1}e_{j+1}$。两个算子的像在各标准输入向量间都正交，所以 $(XB)^*(XB)$ 和 $(BX)^*(BX)$ 的对角分别为 $(j+1)^{-2}$、$j^{-2}$；开方给两列奇异值。$\|B\|_\infty=1$，左乘它是把原像按等距搬走，故 $BX$ 的每项都等于夹乘上界；右乘时，$B$ 的值域缺少 $e_1$，最高奇异方向不再被用到，每项都小于上界。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 先取有限秩 $R$ 逼近 $X$，用（15.2）得
$$
\|P_mXP_m-X\|_p\le2\|X-R\|_p+\|P_mRP_m-R\|_p .
$$
$P_m$ 强收敛到恒等，在任意固定有限维子空间的单位球上一致收敛。应用到 $R$ 的值域和 $R^*$ 的值域，得到 $\|(P_m-I)R\|_\infty$ 和 $\|R(P_m-I)\|_\infty$ 均趋零，故 $P_mRP_m-R$ 按算子范数趋零。它的秩不超过 $2\operatorname{rank}R$，所以 $S_p$ 范数也趋零。最后让 $\|X-R\|_p$ 降到零。

反过来，若 $\|P_mXP_m\|_p\le C$，任取有限维 $E$。$\|(P_mXP_m-X)P_E\|_\infty$ 至多为 $\|X\|_\infty\|(P_m-I)P_E\|_\infty+\|(P_m-I)XP_E\|_\infty$，由 $E$ 和 $X(E)$ 有限维而趋零。再左压到 $E$，便得到在固定有限矩阵空间内的 $X_E$，它的范数仍不超过 $C$（各近似压缩由（15.2）控制）。命题 15.2 适用，故确可从这一组压缩推出相同结论。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 按式（16.1）逐段求和，
$$
K(t,X)=
\begin{cases}
4t,&0<t\le2,\\
t+6,&2\le t\le3,\\
9,&t\ge3.
\end{cases}
$$
在 $0\le c\le4$ 内，削顶费用为 $9+(t-3)c$（$0\le c\le1$）或 $8+(t-2)c$（$1\le c\le4$），因为剩下的最大奇异值恰是 $c$。$t=3/2$ 时两段严格递减，只有 $c=4$ 最优；$t=2$ 时第一段递减、第二段常值，恰好 $c\in[1,4]$ 最优。高于 $4$ 的阈值与 $c=4$ 产生的是同一个拆分，不给出新的选择。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 若输出正交，定义式已经给出两个奇异方向，奇异值是 $a,b$，所以
$$
K(t,A+B)=a\min(t,1)+b\min((t-1)_+,1).
$$
若 $v_1=v_2=v$，则 $(A+B)w=\langle w,au_1+bu_2\rangle v$，只有一个奇异值 $\|au_1+bu_2\|=(a^2+b^2)^{1/2}$。因而此时的费用是 $(a^2+b^2)^{1/2}\min(t,1)$。当 $t\ge2$ 时，正交输出的费用 $a+b$ 严格大于同一输出的费用。两个加数各自的奇异值没有变化，有变化的是它们叠加后是否继续占据不同方向。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 设 $\theta=1-1/p$。阶梯函数 $s_X(r)=\lceil r\rceil^{-1/p}$ 满足 $s_X(r)\le r^{-1/p}$，所以对每个 $t>0$，$t^{-\theta}K(t,X)\le p'$。反向因 $\lceil r\rceil\le r+1$，
$$
t^{-\theta}\int_0^t s_X(r)\,dr
\ge p't^{-\theta}\big((t+1)^{\theta}-1\big)\longrightarrow p'.
$$
因此弱插值范数和式（16.4）的距离都等于 $p'$。若 $r\ge1$，则 $r^{1/p}s_X(r)\ge 2^{-1/p}$，故在 $[1,\infty)$ 上以 $dr/r$ 积分的任何有限 $q$ 范数都发散。由式（16.3），没有任何有限 $q$ 的成员资格。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 设 $U=A+B$，其中 $A\in S_1$。取一列正交单位向量 $e_j$；它弱收敛到零，因为对每个固定向量，Bessel 不等式给出的配对平方和有限。紧算子 $A$ 把这列向量送到范数趋零的列：先以有限秩逼近 $A$，有限秩时所有有限个坐标均趋零。故 $\|B\|_\infty\ge\limsup_j(\|Ue_j\|-\|Ae_j\|)=1$。任何拆分费用至少 $t$，而取 $A=0,B=U$ 达到。归一化费用 $t^{1-\theta}$ 随 $t\to\infty$ 发散，普通的每一个中间插值范数均无限。若只保留 $m$ 个输入方向，则得到秩 $m$ 的算子，费用变成 $\min(t,m)$；归一化量在 $t=m$ 时已有 $m^{1-\theta}$，无法使用一个与 $m$ 无关的上界。这个有限秩截断序列也不在算子范数下逼近 $U$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 在引理 16.1 的证明中，将 $\alpha_j^2,\beta_j^2$ 分别换成 $\sum_i\lambda_i|\langle u_i,r_j\rangle|^2$、$\sum_i\lambda_i|\langle l_j,v_i\rangle|^2$。因 $\lambda_i\le1$，两者仍各不超过 $1$，而总和分别至多 $\sum_i\lambda_i\le t$。展开并用 Cauchy–Schwarz 后，得到权重 $\omega_j\in[0,1]$、$\sum_j\omega_j\le t$。令 $m=\lfloor t\rfloor$、$\tau=t-m$、$c=\sigma_{m+1}(X)$，则
$$
\sum_j\sigma_j\omega_j
\le\sum_{j\le m}\sigma_j\omega_j+c\left(t-\sum_{j\le m}\omega_j\right)
\le\sum_{j\le m}\sigma_j+\tau c.
$$
反向取原左右奇异方向，前 $m$ 个权重置 $1$，第 $m+1$ 个置 $\tau$；缺失的方向只对应零贡献，可不取。两界相同。对抽出的配对数，先对任意有限子集吸收复相位，使其贡献等于配对的绝对值之和，再选相应权重；这种相位调整不破坏正交性。配对值趋零，因为 $X$ 紧且输入单位组弱趋零，因此可按绝对值取最大的有限项和最后一个分数项。上述界使这一序列的 $K(t;\ell^1,\ell^\infty)$ 不超过 $\Phi_t(X)$，上下相同时即可能取等。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 由定理 17.2，可只看前 $m$ 项全为 $\lambda$ 的序列。把任何拆分先投影到这 $m$ 个位置，再在块内取系数平均；投影及取平均在两个端点都不增加范数（后者由 Hölder，$\infty$ 情形直接）。故只需拆 $\lambda=a+b$，费用为 $m^{1/p_0}|a|+tm^{1/p_1}|b|$。它至少为两系数中较小者乘上 $\lambda$，并可把全部系数放入较便宜端取等。令 $t_*=m^\delta$，归一化费用在 $t_*$ 左边按 $t^{1-\theta}$ 增、右边按 $t^{-\theta}$ 降，峰值为 $\lambda m^{1/p}$。因此
$$
\|X\|_{\theta,q}=\lambda m^{1/p}
\left(\frac{1}{q(1-\theta)}+\frac{1}{q\theta}\right)^{1/q}
\quad(q<\infty),\qquad
\|X\|_{\theta,\infty}=\lambda m^{1/p}.
$$
两项积分来自将 $t/t_*$ 分别在 $(0,1)$ 和 $(1,\infty)$ 上求幂积分。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 用式（17.1）化为两坐标。若右项的最大绝对值是 $c$，则左项的两坐标绝对值分别至少为 $(4-c)_+$、$(1-c)_+$；在高度 $c$ 同时截断得到等号。可以把 $c>4$ 改为 $4$，不增加费用。令 $h(c)=\big((4-c)_+^2+(1-c)_+^2\big)^{1/2}$。它在 $1\le c\le4$ 上为 $4-c$；当 $0\le c\le1$ 时，设 $z=5-2c$，则 $h(c)=\sqrt{(z^2+9)/2}$、$-h'(c)=\sqrt2\,z/\sqrt{z^2+9}$，从 $5/\sqrt{17}$ 递减到 $1$。因此
$$
K(t,X)=
\begin{cases}
4t,&0<t\le1,\\
\big(5t+3\sqrt{2-t^2}\big)/2,&1<t<5/\sqrt{17},\\
\sqrt{17},&t\ge5/\sqrt{17}.
\end{cases}
$$
首尾段由 $c=4$、$c=0$ 取得；中段由 $h'(c)=-t$ 得 $z=3t/\sqrt{2-t^2}$，代入 $h(c)+tc$ 即得。$t=1$ 时 $[1,4]$ 均可，另一个分界处内点退到 $c=0$，公式连续。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 原序列递减，二进重排项为 $(1+j\log2)^{-\beta}$。故对有限 $q$，范数有限等价于级数 $\sum_{j\ge0}(1+j\log2)^{-\beta q}$ 收敛，即 $\beta q>1$；$q=\infty$ 时均有界。所有给出同一中间 $p$ 的端点对，在 $q=\infty$ 的空间上范数等价，故有限秩闭包也一致。用式（16.4）之后的判据，$j^{1/p}\sigma_j(X)=(1+\log j)^{-\beta}$ 恰在 $\beta>0$ 时趋零。这解释了 $\beta=0$ 虽可入弱空间却无法在该范数下舍去尾巴。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 若 $X=A+B$、$A\in S_{p_0}$，则紧性给 $Ae_j\to0$，理由与练习 16.4 相同。故 $\langle Be_j,e_j\rangle=1-\langle Ae_j,e_j\rangle\to1$，由任一对角元素都不超过 $\|B\|_\infty$ 可知 $\|B\|_\infty\ge1$。取下确界即得 $K(t,X)\ge t$，因而任何真正中间指数的归一化费用均发散。若 $\|X\|_\infty=1$，对每个基向量有
$$
\|Xe_j-e_j\|^2=\|Xe_j\|^2+1-2\operatorname{Re}\langle Xe_j,e_j\rangle\le0.
$$
故 $Xe_j=e_j$ 对所有 $j$ 成立，连续性给 $X=I$。这里最后一步实际上没有用自伴性。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 令 $2^j\le m<2^{j+1}$。由单调性和定理 17.4 的证明，
$$
m^{1/p}\sigma_m(X)\le 2^{1/p}2^{j/p}\sigma_{2^j}(X)\le C\|X\|_{\theta,q}.
$$
式（15.1）说明左边的奇异值是所求最佳秩误差，并由奇异值截断取得。有限 $q$ 时二进项组成 $\ell^q$ 序列，随 $j\to\infty$ 趋零，便得逐个元素的 $o(m^{-1/p})$。但是取秩 $m$、奇异值均为 $\lambda_m$ 的算子，按练习 17.1 选 $\lambda_m$ 使其插值范数为 $1$，则 $\lambda_m=c\,m^{-1/p}$，常数 $c>0$ 与 $m$ 无关。它的秩小于 $m$ 的最佳误差正是 $\lambda_m$，所以单位球上的任何 $C m^{-(1/p+\varepsilon)}$ 上界都在 $m$ 足够大时失效。甚至单位球上的一致 $o(m^{-1/p})$ 也不成立。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**习题 18.1 解。** 在左右奇异向量各自的外积基中，第二外幂变成对角，条目对应三组下标 $(1,2),(1,3),(2,3)$，所以奇异值为 $12,4,3$，最大者为 $12$。$4+3=7$ 是前两个奇异值的和，它不是二维面积伸长。比如统一把原矩阵放大两倍，两个奇异值的和放大两倍，而二维面积伸长放大四倍。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**习题 18.2 解。** 两个矩阵的奇异值序列都为 $(3,1)$，乘积 $AB=3I$ 的序列为 $(3,3)$。$k=1$ 时 (18.1) 是 $3\le9$，未取等；$k=2$ 时是 $9\le (3\cdot1)^2=9$，正好取等。若试图逐项断言 $s_j(AB)\le s_j(A)s_j(B)$，则 $j=2$ 时会得到假的 $3\le1$。第一批方向没有用满的伸长可以改变后面方向的单项比较。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**习题 18.3 解。** 例如 $A=B=\operatorname{diag}(3,1)$，则 $AB=\operatorname{diag}(9,1)$，$\|AB\|_1=10$，两侧 $S_2$ 范数皆为 $\sqrt{10}$，给出等号。上一题则是 $AB=3I$，故 $\|AB\|_1=6$，而 $\|A\|_2\|B\|_2=10$ 不变。单个算子的奇异值并没有记录其与另一个算子方向对齐的方式，所以相同的单体范数可以给不同的乘积范数。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**习题 18.4 解。** 两个算子的奇异值都是 $j^{-3/4}$，因为对 $B$，各个单位基向量的像仍相互正交，$B^*B$ 在该基上的条目为 $j^{-3/2}$。这列奇异值平方可和，故两者属于 $S_2$，但本身不可和，因而不是迹类。另一方面
$$
 AB e_j=j^{-3/4}(j+1)^{-3/4}e_{j+1}.
$$
这些权重已经降序，正是 $AB$ 的奇异值；它们逐项不超过 $j^{-3/2}$，所以和收敛。也可直接用 (18.2) 检查 $AB\in S_1$。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**习题 18.5 解。** 因 $P,Q$ 都是收缩，$PQ$ 的奇异值至多为一；其秩至多 $m=\min(k,\ell)$，故 $\|PQ\|_r^r\le m$。当 $m=0$ 时两侧为零且较小像空间自动包含在另一空间中。若 $k\le\ell$ 且 $m>0$，在 $QP=(PQ)^*$ 的 $k$ 维输入 $\operatorname{ran}P$ 上看奇异值。若取等，每个奇异值都为一，故 $Q$ 在这个空间保持所有范数；对正交投影，这只可能发生在 $\operatorname{ran}P\subseteq\operatorname{ran}Q$。该包含也足够，因为此时 $QP=P$。若 $\ell\le k$，交换两者即可。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**习题 19.1 解。** $3/2$ 的共轭指数为 $3$，以上界 $\|B\|_3=(2^3+1^3)^{1/3}=9^{1/3}$。选与 $B$ 对齐的
$$
 A=9^{-2/3}\operatorname{diag}(4,1).
$$
其 $3/2$ 次奇异值和是 $9^{-1}(4^{3/2}+1)=1$，所以 $A$ 恰为单位范数。迹为 $9^{-2/3}(2\cdot4+1)=9^{1/3}$，于是达到上界。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**习题 19.2 解。** 令 $Be_j=j^{-1}e_j$。配对中的 $B^*$ 仍为 $B$，其有限块迹与题目给出的截断和相同。这个级数在 $S_2$ 上绝对收敛，因为 Cauchy–Schwarz 可以用 $\sum_j |\langle Ae_j,e_j\rangle|^2\le\|A\|_2^2$ 来控制对角。$B\in S_2$，范数为 $(\sum_j j^{-2})^{1/2}=\pi/\sqrt6$。由 (19.2) 它就是读数范数；也可取 $A=B/\|B\|_2$ 达到。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**习题 19.3 解。** 迹泛函就是与 $I$ 的配对，$I$ 的算子范数为一，按 (19.2) 在 $S_1$ 上的范数为一；一维投影已经达到。若有一个在 $\mathcal K(H)$ 上的有界读数与所有有限秩迹吻合，令 $P_n$ 为前 $n$ 维投影，则 $\|P_n\|_\infty=1$ 而读数是 $n$，这不可能被同一常数控制。这就分开了同为熟悉端点的两个对偶问题。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**习题 19.4 解。** 此处 $B=\operatorname{diag}(1/j)$ 是有界算子，算子范数为一，所以透过 (18.2)，对 $A\in S_1$ 的 $B^*A$ 仍迹类，所得读数范数为一。若存在在 $\mathcal K(\ell^2)$ 上的同读数延拓，它在 $\|P_n\|_\infty=1$ 的有限秩投影上必须取 $\sum_{j=1}^n1/j$；该和无界，矛盾。等价地，所需配对算子的所有矩阵元素已经由有限秩读数固定成 $B$ 的元素，而 $B$ 不是迹类。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**习题 19.5 解。** 因 $I$ 不紧，分解 $K+\alpha I$ 唯一，$\ell$ 因而定义无歧义。任取一个正交归一列 $(e_n)$；它弱趋零，紧性使 $Ke_n$ 强趋零。从而 $\|K+\alpha I\|_\infty\ge\lim_n\|(K+\alpha I)e_n\|=|\alpha|$，所以泛函范数至多一，并在 $I$ 处取到一。用复 Hahn–Banach 定理可将它延拓到 $\mathcal B(H)$。若某份延拓等于 $\operatorname{Tr}(B^*\,\cdot\,)$ 且 $B$ 迹类，它在所有秩一矩阵单位上的零值迫使 $B$ 的每个矩阵元素为零，故在 $I$ 处也应取零，与 $\ell(I)=1$ 矛盾。

</div>


## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解。** 两个方向分别求几何级数：
$$
\|h\|_{\ell^1}
=\frac{1}{1-2^{-\theta}}+\frac{1}{2^{1-\theta}-1}.
$$
第一项含 $j=0$ 和所有正 $j$，当 $\theta\downarrow0$ 时发散，第二项有有限极限。第二项来自 $j<0$，当 $\theta\uparrow1$ 时发散而第一项有限。这与核在两个方向上分别失去指数衰减对应。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解。** 置 $w_k=2^{\theta k}/\max(1,2^k)$，块费用为 $\|u_k\|/w_k$。由三角不等式和 Hölder，
$$
\|x\|\le \sum_k\|u_k\|
\le\|w\|_{\ell^{q'}}\left\|(\|u_k\|/w_k)_k\right\|_{\ell^q}.
$$
所以 $\|x\|_{J,d}\ge\|x\|/\|w\|_{\ell^{q'}}$。当 $1<q<\infty$，取 $u_k=w_k^{q'}x/\sum_j w_j^{q'}$，则各项相加等于 $x$，且因 $(q'-1)q=q'$，费用恰为下界。$q=1$ 时，$w$ 的最大值一在 $k=0$ 取得，只在这一块取 $x$ 即达最优；$q=\infty$ 时取 $u_k=w_kx/\sum_jw_j$，费用逐项固定为 $\|x\|/\|w\|_{\ell^1}$。三种情况都得到所求等式，也说明即使同一端点对，$K$ 与 $J$ 的常数也不必相同。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解。** 误差是尾和 $\sum_{|k|>N}u_k$，由 (20.1) 它的 $K$ 二进范数不超过 $\|h\|_{\ell^1}$ 乘尾费用范数。当 $q<\infty$，对两侧几何尾分别求和，得到
$$
\left\|x-\sum_{|k|\le N}u_k\right\|_{K,d}
\le C\|h\|_{\ell^1}
   \left(\frac{2\,2^{-\alpha q(N+1)}}{1-2^{-\alpha q}}\right)^{1/q}.
$$
对于 $q=\infty$，直接对尾费用取上确界，得 $C\|h\|_{\ell^1}2^{-\alpha(N+1)}$。这一端点也收敛，因为题设已经保证具体表示的块费用趋零，并非对所有有限无穷范数表示都有这个性质。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解。** 若 $x=\sum_k u_k$ 于 $A_0+A_1$，端点有界性给 $Tx=\sum_k Tu_k$ 于和空间，因为 $K_B(1,Tz)\le\max(M_0,M_1)K_A(1,z)$。令 $v_\ell=Tu_{\ell+m}$，有
$$
J_B(2^\ell,v_\ell)
\le M_0\max\{\|u_{\ell+m}\|_{A_0},2^\ell(M_1/M_0)\|u_{\ell+m}\|_{A_1}\}
=M_0 J_A(2^{\ell+m},u_{\ell+m}).
$$
乘 $2^{-\theta\ell}$ 就多出 $2^{m\theta}$，移位不改变 $\ell^q$ 范数。对表示取下确界，得 $\|Tx\|_{J,d}\le M_0^{1-\theta}M_1^\theta\|x\|_{J,d}$。若改回 $K$ 二进范数，两次用 (20.2) 即给相同的端点指数和一个只依赖 $\theta$ 的常数。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解。** 在相同的端点范数下，块在价格 $2^k$ 的费用是 $b_k\|v_k\|$，其中 $b_k=2^{-\theta k}\max(1,2^k)$。对每个允许的分解，费用之和至少为 $(\min b_k)\sum_k\|v_k\|\ge(\min b_k)\|x\|$。取一个最小的 $b_k$ 所在位置直接放入 $x$，其余放零，就达到这个下界。当五个价格都趋于零时，最终每个都小于一，成本倍率成为 $(2^k)^{-\theta}$；最便宜的是其中最大的价格，但连这个最大价格也趋零，所以只要 $x\ne0$，最优费用也趋于正无穷。这和允许所有价格、总能选 $2^0=1$ 的情形不同。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解。** $J(t,u)=\max(a,tb)|u|$，所以泛函范数为 $|\gamma|/\max(a,tb)$。两端对偶范数为 $|\gamma_0|/a,|\gamma_1|/b$。拆分 $\gamma=\gamma_0+\gamma_1$ 的费用为 $|\gamma_0|/a+|\gamma_1|/(tb)$，由三角不等式至少为 $\min(a^{-1},(tb)^{-1})|\gamma|$，把 $\gamma$ 全分到更便宜的一端即达下界。这和所算的 $J$ 对偶范数相同，且显示了 $t$ 应出现在倒数位置。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解。** 按上确界的定义，先选 $k_0$ 使 $d_{k_0}>M$。再按单块对偶范数的定义取 $u_{k_0}\in\Delta$，使 $2^{-\theta k_0}J(2^{k_0},u_{k_0})\le1$ 且 $|\ell(u_{k_0})|>M$，其它块取零。因为块费用总和不超过一，任意这样的序列与 $\ell$ 的绝对配对都不超过 $\sum_k d_k c_k\le(\sup_k d_k)\sum_k c_k$。反过来只用一个价格就可接近 $\sup_k d_k$，所以正确的对偶读数是 $\ell^\infty$ 上确界，不是把不同价格的读数加起来。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解。** 第 8 章的二次归一化下，中间 Hilbert 范数是 $\ell^2(w)$ 范数，其中 $w(j)=w_0(j)^{1-\theta}w_1(j)^\theta$。以逐坐标配对识别时，其对偶为 $\ell^2(w^{-1})$：Cauchy–Schwarz 给上界，取与对偶系数成权重反比的向量后用有限部分求和趋于取等。对偶端点的权重分别是 $w_i^{-1}$；在同一 $\theta$ 下作几何插值恰给 $(w_0^{-1})^{1-\theta}(w_1^{-1})^\theta=w^{-1}$。因此在这个二次规范中识别是等距的。未经二次化的 $K$ 费用与 $K_2$ 只满足 $K_2\le K\le\sqrt2K_2$，且第 8 章还有归一化积分常数，所以这个等距不能直接搬到普通 $K$ 范数。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解。** 令 $u=x-x^{(N)}$ 为尾项。因 $x^{(N)}$ 在 $\ell^1$，例 21.3 的下界直接给 $\|u\|_{K,d}\ge1/\theta$。上界也可精确给出：对任意拆分 $x=a+b$，把前 $N$ 坐标同时在 $a,b$ 中置零，得到 $u$ 的一个拆分，且两端范数不增加，所以 $K(t,u)\le K(t,x)$。在 $t=2^k\ge1$，例中整数公式和递减积分比较给
$$
t^{-\theta}K(t,x)\le t^{-\theta}\left(1+\frac{t^\theta-1}{\theta}\right)\le1/\theta .
$$
在 $t<1$，$t^{-\theta}K(t,x)\le t^{1-\theta}\|x\|_\infty\le1$。因此 $\|u\|_{K,d}=1/\theta$，每次删去有限头部都不降低这个二进无穷范数的远尾下界。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解。** 交空间是 $A_0$。取 $\ell_1(x,y)=y$，其在 $A_1$ 上是范数为一的非零泛函，却在 $\Delta$ 上恒为零。正则性用于让限制 $A_i^*\to\Delta^*$ 为单射：若 $\Delta$ 在 $A_i$ 中稠密，连续泛函在稠密子空间为零就处处为零。这里 $\Delta$ 不在 $A_1$ 中稠密，故会丢失非零方向。若要单独讨论它在交空间上的限制，得到的是零读数，不能一边把它与零识别，一边保留它在原 $A_1^*$ 中的正范数。

</div>


## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**练习 22.1 解。** 对中间二进单位球上的 $x$，已知 $\|Tb_x\|\le 2^{1+\theta}M_1 t^{-(1-\theta)}$。若 $M_1>0$，可取
$$
t\ge\max\left\{1,\left(\frac{2^{2+\theta}M_1}{\epsilon}\right)^{1/(1-\theta)}\right\}.
$$
则 $2^{1+\theta}M_1 t^{-(1-\theta)}\le\epsilon/2$，而紧端点中所有 $a_x$ 落在半径 $2^{1+\theta}t^\theta$ 的球内。若 $M_1=0$，该部分误差恒为零，任意取 $t>0$ 即可。紧端点的半径可以依赖给定精度，但不能依赖具体输入。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**练习 22.2 解。** 对 $1=u+v$，有 $a|u|+tb|v|\ge\min(a,tb)$，且把 $1$ 完全放在便宜端点便取等，故 $K(t,1)=\min(a,tb)$。按 $a/b$ 切开积分，在 $\theta=1/3,q=2$ 得
$$
\|1\|_{\theta,2}^2=a^{4/3}b^{2/3}\left(\frac{1}{2(2/3)}+\frac{1}{2(1/3)}\right)=\tfrac94 a^{4/3}b^{2/3}.
$$
因此精确范数是 $\frac32 a^{2/3}b^{1/3}$，与 (22.3) 完全相等。就仅凭两端范数给出的统一乘积估计而言，这个常数不能普遍降低。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**练习 22.3 解。** 同一拆法 (22.2) 仍有效。当 $t\downarrow0$，仅有界的 $A_0$ 部分的输出范数由 $2^{1+\theta}t^\theta\|T|_{A_0}\|$ 控制，能一致变小。先按精度选一个固定的小 $t$；此时 $\|b_x\|_{A_1}\le2^{1+\theta}t^{\theta-1}$ 可能较大，但仍是与输入无关的有限半径。紧端点 $A_1$ 将这个球的像变成全有界集，再加入小误差即可。这和原证明的区别是价格趋于零，而不是无穷大。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**练习 22.4 解。** 作为 $\ell^2\to B_0$ 算子，尾部乘子范数是 $(N+1)^{-2}$，趋零，故为有限秩截断的范数极限而紧。作为 $\ell^2\to B_1$ 算子，其平方范数为 $\sum_jj^4j^{-4}|x_j|^2=\|x\|_2^2$，即有界且等距（不是紧的）。$q=2$ 的二次归一化中间权重为 $j^{4\theta}$，故尾部的逐坐标放大因子是 $j^{-2(1-\theta)}$。取所有 $j>N$ 的上确界，并在第 $N+1$ 归一基向量上取等，得精确尾范数 $(N+1)^{-2(1-\theta)}$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**练习 22.5 解。** 尾误差为 $(N+1)^{-s(1-\theta)}$。固定 $N$ 时，随着 $\theta\uparrow1$ 该值趋一，所以在整个 $(0,1)$ 上的上确界是一（对 $N\ge1$ 不取到）。限制 $\theta\le1-\delta$ 后，上确界在 $\theta=1-\delta$ 处，等于 $(N+1)^{-s\delta}$。它随 $N$ 趋零，故在离非紧端点至少 $\delta$ 的范围内，有限秩逼近可以对所有参数使用同样的 $N$。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**练习 23.1 解。** 无论权重 $w_i(j)$ 如何，删掉若干坐标只会减小 $\sum_j w_i(j)|x_j|^2$，所以 $\|P_N\|_{B_i\to B_i}\le1$。对任意 $x\in B_0$（事实上任一端都行），平方尾和 $\sum_{j>N}w_0(j)|x_j|^2$ 趋零，所以强收敛。每个 $P_N$ 的范围包含于同一个由前 $N$ 个基向量张成的空间；这些基向量在两端都存在且范数有限。没有用到两权重的可比性。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**练习 23.2 解。** 端点零的逐坐标放大因子是 $j^{-1}$，故有界且因趋零而紧。端点一的因子是 $j^{-1}\sqrt{j^4/j^2}=1$，故有界但不紧。中间归一算子逐坐标的放大因子为 $(j^{-1})^{1-\theta}1^\theta=j^{-(1-\theta)}$，故 (23.2) 给尾误差 $(N+1)^{-(1-\theta)}$。对每个内点参数趋零，而衰减率在接近端点一时变慢。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**练习 23.3 解。** 由式（23.1），误差不超过 $C^{1-\theta}M^\theta N^{-s(1-\theta)}$。因此可取
$$
N=\max\left\{1,\left\lceil
\left(\frac{C^{1-\theta}M^\theta}{\epsilon}\right)^{1/(s(1-\theta))}
\right\rceil\right\}.
$$
使用 $P_N T$ 的秩至多为这个 $N$。这只是保证某个给定近似族达到精度的上界：真实端点误差可以严格小于所用估计，而且另一组秩相近的算子也可能更贴近目标，故不应把它当成必要支出。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**练习 23.4 解。** 在 $B_0$ 中，第一部分是压缩投影，追加项的范数至多 $\|x\|_{B_0}/N$，故一致有界且强趋于恒等。而在 $B_1$ 中，测试 $x=e_1$，追加方向 $e_{N^3}$ 的 $B_1$ 范数为 $N^3$，乘 $N^{-1}$ 后仍为 $N^2$，所以算子范数无界。二次归一化的中间权重是 $j$，故
$$
(P_N-I)T x=N^{-1}x_1e_{N^3},\qquad
\|(P_N-I)T\|_{\ell^2\to (B_0,B_1)_{1/2,2}}=N^{1/2}.
$$
最大值在 $x=e_1$ 取得。结论不是 $T$ 失去紧性：它仍为秩一。失效的是「选了在一个端点强收敛的有限秩近似，就能在中间范数逼近」这个推理，原因正是另一端的截断算子范数没有统一控制。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**练习 23.5 解。** 对 $B_1$ 中的紧集 $\overline{T(\operatorname{Ball} A_1)}$ 使用引理 23.1，得 $m_1(N)\to0$；在 $B_0$ 中仍有 $m_0(N)\le \|T\|_{A_0\to B_0}(1+\sup_N\|P_N\|_{B_0\to B_0})$。因此同一个插值乘积估计给 (23.1)，只不过现在趋零的是第二因子。若给出题设的速率，则误差不超过 $M^{1-\theta}C^\theta N^{-s\theta}$。权重在端点一上的指数为 $\theta$，所以衰减指数也从 $s(1-\theta)$ 换为 $s\theta$。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1。** 若 $\operatorname{rank}R<n$，则 $\|T-R\|\le\|T-S\|+\|S-R\|$，对 $R$ 取下确界得 $a_n(T)-a_n(S)\le\|T-S\|$；交换 $S,T$ 即得绝对值。又 $URV$ 仍秩 $<n$，差 $UTV-URV=U(T-R)V$ 的范数至多 $\|U\|\|V\|\|T-R\|$；取下确界得第二式。两式只用范数和秩的基本性质，不需要 Hilbert 内积。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2。** 逐坐标几何平均后是 $(1/2,1/\sqrt2,\sqrt2,1/16)$。排序为 $\sqrt2,1/\sqrt2,1/2,1/16$，所以 $a_3=1/2$，可保留第三、第二坐标。若只取第一、第二，未保留的第三、第四因子最大值为 $\sqrt2$，这才是该截断的实际误差。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3。** 两个共同降序的序列在内点给 $j^{-\gamma}$，其中 $\gamma=(1-\theta)c+\theta d$。秩为至多 $N$ 的最优误差为 $a_{N+1}=(N+1)^{-\gamma}$。所以最少 $N$ 满足 $N+1\ge\epsilon^{-1/\gamma}$，即 $N=\lceil\epsilon^{-1/\gamma}\rceil-1$；直接取这许多最大坐标即可达到。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4。** 两端分别为 $(1,1,1/16,1/16)$ 与 $(1/16,1/16,1,1/16)$。其 $(p,q)$ 两端误差都是 $1/16$，但内点因子为 $(1/4,1/4,1/4,1/16)$，所以 $a_3=1/4,a_4=1/16$。若只给秩二，定理 24.1 已排除误差 $1/16$；必须保留三条出现过端点大因子的坐标，这需要秩三。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5。** 排序不改变乘积。若两个端点的因子乘积都是 $M$，则内点因子的乘积为 $M^{1-\theta}M^\theta=M$，与排列无关。取同一组 $(1,1/4)$、$\theta=1/2$。若两个端点一致排列，内点逼近数是 $(1,1/4)$；若第二端交换，内点成为 $(1/2,1/2)$。最大最小均变化，但两者乘积仍为 $1/4$。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1。** 可取的非零候选为 $2^{-(n-1)}a$ 与 $2^{-(n-1)/2}\sqrt{ab}$。二维项不小于一维项，等价于 $2^{(n-1)/2}\ge\sqrt{a/b}$，也就是允许球数 $2^{n-1}\ge a/b$。若球数还小于轴比，单看最细截面的体积不足以给强于一维长轴的下界。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2。** 目标像是长 $2a$ 的线段，每个半径 $\epsilon$ 球在该直线上的交集是长度至多 $2\epsilon$ 的区间，所以覆盖它必有 $2^{n-1}\epsilon\ge a$。将线段平均切成 $2^{n-1}$ 段，以各段中点为球心，半径 $2^{-(n-1)}a$ 已覆盖。故 $e_n=2^{-(n-1)}a$。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3。** 内点因子为 $j^{-\gamma}$，$\gamma=(1-\theta)c+\theta d$。因子本身已从大到小排，$a_n(T_\theta)=n^{-\gamma}$。由推论 25.2，$e_n(T_\theta)\asymp n^{-\gamma}$，所以幂律问题中两种预算的指数一致；是否有常数一的精确等号，不能从熵数的体积论证推出。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4。** 令 $a_0=n-1$，几何均值为 $2^{-(m+1)/2}$。当 $n\ge2$，连续最优轴数 $m_*=\sqrt{2a_0}$ 使 $m/2+a_0/m$ 最小为 $\sqrt{2a_0}$。向上取整至多使该表达式增加 $1/2$，故
$$
2^{-\sqrt{2(n-1)}-1}\le \eta_n
 \le 2^{-\sqrt{2(n-1)}-1/2}.
$$
把左边原样送进 $e_n$ 下界，右边乘 $2\sqrt5$ 给上界。主指数为 $-\sqrt{2(n-1)}$，基底为二；$n=1$ 时 $e_1=1/2$。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5。** 记 $G_m=(\prod_{j=1}^m\sigma_j)^{1/m}$。只有 $m=1,\ldots,r$ 的候选为正；对任意 $m<r$，它与 $m=r$ 项的比值为 $(G_m/G_r)\,2^{-(n-1)(1/m-1/r)}$，趋零。因候选有限，充分大的 $n$ 时最大项正是 $G_r\,2^{-(n-1)/r}$。由 (25.2)，$e_n$ 与这个值成常数倍，始终为正；而线性近似可直接取算子本身，$a_n=0$ 对 $n>r$ 成立。

</div>

## 第二十六章

[返回本章](26_entropy_number_budget_calculus_and_finite_rank_covers.md)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** 使用复合规则，
$$
 e_{3+4-1}(ST)\le e_3(S)e_4(T)\le\tfrac14\cdot\tfrac15=\tfrac1{20}.
$$
两个预算分别为 $2^{3-1}=4$ 与 $2^{4-1}=8$ 个球，组合球数至多 $4\cdot8=32=2^{6-1}$。因熵数定义是下确界，若半径界并未达到，可以用任意稍大的半径构造覆盖，再取极限；上界 $1/20$ 仍成立。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** 和算子覆盖球的球心取三个原覆盖球心之和，故最多 $4\cdot8\cdot2=64=2^6$ 个球，半径不超过
$$
 \frac1{10}+\frac1{20}+\frac1{40}=\frac7{40}.
$$
对应第七个二进制熵数的上界为 $e_7\le7/40$。乘合的球数并不意味着误差相乘；加法时误差应按三角不等式相加。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** $R=1,\varepsilon=1/2,d=3$，体积下界为 $(1/(1/2))^3=8$。贪心分离点的覆盖上界为
$$
 (1+2/(1/2))^3=5^3=125.
$$
所以最少覆盖球数介于八与一百二十五之间。这两个通用界不利用具体单位球形状，因此不应将任一端误认为必然精确。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** 复秩最多三意味着实维数最多六。若秩为零熵数当然为零，否则使用 (26.2) 得
$$
 e_{25}(T)\le4\cdot2\cdot2^{-24/6}=\frac12.
$$
若实际为实秩三，指数分母可用三，得到 $e_{25}(T)\le8\cdot2^{-24/3}=1/32$。这一差异完全来自实维数的覆盖体积指数。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** 单位球像是区间 $[-a,a]$，用 $N=2^{n-1}$ 个半径 $\varepsilon$ 的闭区间覆盖至少要求 $2N\varepsilon\ge2a$。将原区间平均分为 $N$ 段并用各段中点作球心，恰好达到 $\varepsilon=a/N$。故
$$
 e_n(T)=a2^{-(n-1)},\qquad
 a_1(T)=a,\quad a_m(T)=0\quad(m\ge2).
$$
因此对每个 $m\ge2$，熵数仍严格正而逼近数已等于零，不可能普遍要求 $e_m(T)\le C a_m(T)$，更不可能有逐项双边常数倍比较。不过它并不妨碍由一段逼近数共同控制某个熵数。

</div>

## 第二十七章

[返回本章](27_carl_polynomial_entropy_bounds_from_approximation_numbers.md)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1** 代入 $\varepsilon_j=M2^{-4}2^{-(4-j)}$，依次得到 $M/128,M/64,M/32,M/16$。总和为
$$
 M\left(\frac1{128}+\frac2{128}+\frac4{128}+\frac8{128}\right)
 =\frac{15M}{128}<\frac M8=2M2^{-4}.
$$
保留末块粗尺度误差的同时，之前各块的误差按几何级数缩小，因此不需为它们再付出一个块数因子。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2** 令 $k=J-j$，则
$$
 \sum_{j=1}^J2^j(J-j)=2^J\sum_{k=0}^{J-1}k2^{-k}
 <2^J\sum_{k=0}^\infty k2^{-k}=2^{J+1}.
$$
若将每个 $2^j$ 都替换为 $2^J$，上界就变成 $2^J\sum_{k=0}^{J-1}k=2^JJ(J-1)/2$，相对原来同阶于 $2^J$ 的成本多出二次的块数因子。该因子来自过于粗暴地给每一块同样的维数预算，而不来自函数实际的覆盖需求。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3** 所知最大秩下标 $128=2^7$，正好足够使用定理。取 $\alpha=2,J=7$，
$$
 e_{128D_2+1}(T)\le4M2^{-14}=\frac{M}{4096}.
$$
对应球数预算为 $2^{128D_2}$。此估计不要求 $m>128$ 后的逼近数满足相同幂律，因为块构造只涉及下标不超过 $128$ 的近似。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4** 截取前 $n-1$ 个坐标立即给 $a_n\le n^{-3/2}$；任意更低秩算子在前 $n$ 个坐标张成的空间内有非零核，取其中单位向量，原对角算子在此空间内的最小放大率为 $n^{-3/2}$。故
$$
 a_n(T)=n^{-3/2}.
$$
第二十五章体积下界取 $m=n$，得 $e_n(T)\ge2^{-(n-1)/n}(n!)^{-3/(2n)}\ge\tfrac12n^{-3/2}$，本章给上界 $e_n(T)\le C_{3/2}n^{-3/2}$。因此幂次达到精确阶。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5** 定理 27.3 分别给 $e_k(T)\le C_\alpha Mk^{-\alpha}$ 与 $e_\ell(S)\le C_\beta K\ell^{-\beta}$。令 $k=\lfloor(n+1)/2\rfloor$、$\ell=n+1-k$，则 $\ell+k-1=n$ 且各自至少 $n/2$。上一章复合规则得
$$
 e_n(ST)\le e_\ell(S)e_k(T)
 \le 2^{\alpha+\beta}C_\alpha C_\beta MK n^{-(\alpha+\beta)}.
$$
如果两算子的非零方向彼此错开，复合甚至可能为零，所以这种上界不自动意味着相同阶的下界。

</div>
