# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 两个变量的分布函数不相同，但独立性足以使用命题 1.2 的乘积公式。代入定义 1.5，得到
$$
F_{M_2}(t)=
\begin{cases}
0,&t<0,\\
(1-e^{-t})(1-e^{-2t}),&t\ge 0.
\end{cases}
$$
取 $t=\log 2$，两个因子分别是 $1/2$ 和 $3/4$。因此 $\Pr(M_2>\log 2)=1-(1/2)(3/4)=5/8$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 令 $Y_n=\lambda M_n-\log n$，题中的概率等于 $\Pr(Y_n\le x_n)$，其中 $x_n=(a-1)\log n+b$。定理 1.8 只能直接用于固定的读数；若 $a=1$，读数固定为 $b$，答案就是 $G(b)$。

若 $a<1$，则 $x_n\to-\infty$。任取 $0<\varepsilon<1$，由定义 1.7 中 $G$ 的左端极限，可以选定 $L$ 使 $G(L)<\varepsilon/2$。当 $n$ 足够大时，$x_n\le L$，且由定理 1.8，$\Pr(Y_n\le L)<\varepsilon$。因此 $\Pr(Y_n\le x_n)<\varepsilon$，极限为零。

若 $a>1$，则 $x_n\to+\infty$。选定 $R$ 使 $G(R)>1-\varepsilon/2$。当 $n$ 足够大时，$x_n\ge R$，且 $\Pr(Y_n\le R)>1-\varepsilon$，所以 $\Pr(Y_n\le x_n)>1-\varepsilon$，极限为一。综上，
$$
\lim_{n\to\infty}\Pr(\lambda M_n\le a\log n+b)=
\begin{cases}
0,&a<1,\\
\exp(-e^{-b}),&a=1,\\
1,&a>1.
\end{cases}
$$

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 由命题 1.2 和定义 1.5，$F_{M_n}$ 在负半轴为零，在 $[0,\infty)$ 上连续、严格递增，从零趋向一。因此对 $0<p<1$，有唯一的正数 $q_{n,p}$ 满足题意。解 $(1-e^{-\lambda q_{n,p}})^n=p$ 得
$$
q_{n,p}=-\frac1\lambda\log(1-p^{1/n}).
$$
令 $c=-\log p>0$，$h=c/n$。由于 $p^{1/n}=e^{-h}$，且 $x_p=-\log c$，所求偏差可写成
$$
\lambda q_{n,p}-\log n-x_p
=-\log\left(\frac{1-e^{-h}}{h}\right).
$$
用命题 1.11 证明中的积分估计。因为在 $0<s<h$ 上有 $e^{-h}<e^{-s}<1$，所以不等式可取严格形式：
$$
e^{-h}<\frac{1-e^{-h}}{h}<1.
$$
取负对数，得到偏差严格介于 $0$ 与 $h=c/n$ 之间。因此 $\lambda q_{n,p}-\log n\to x_p$。由定义 1.7，$G(x_p)=p$，所以这个极限也是标准 Gumbel 分布的 $p$ 分位数。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 记 $u_+=\max\{u,0\}$。由命题 1.14，对每个 $x\ge 0$，尾概率 $\Pr(D_n>x)$ 等于 $((1-x/n)_+)^n$。事件 $\{a<D_n\le b\}$ 是从 $\{D_n>a\}$ 中去掉 $\{D_n>b\}$，所以
$$
\Pr(a<D_n\le b)=((1-a/n)_+)^n-((1-b/n)_+)^n.
$$
此式在 $a$ 或 $b$ 超过 $n$ 时也成立。对固定的 $a,b$，由命题 1.14 的极限，两项之差趋于 $e^{-a}-e^{-b}$。

由题给的尾积分公式，
$$
\mathbb E[D_n]=\int_0^n(1-x/n)^n\,dx
=n\int_0^1 u^n\,du=\frac{n}{n+1}.
$$
按定义 1.5，参数为 $1$ 的指数分布在 $x\ge 0$ 处的尾概率是 $e^{-x}$，故其均值为 $\int_0^\infty e^{-x}\,dx=1$。这与直接算出的 $\mathbb E[D_n]$ 的极限一致。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 对 $0\le s\le 1$，事件 $\{X_i>1-s\}$ 等于 $\{U_i<s^2\}$。依定义 1.13 和定义 1.1 后的连续性论证，这个事件的概率为 $s^2$，包括 $s=0$ 和 $s=1$。因此 $X_i$ 的分布函数在 $[0,1]$ 上为 $1-(1-t)^2$，区间外分别为 $0$ 和 $1$，在全实轴上连续。各 $X_i$ 仍相互独立，因为涉及各 $X_i$ 的事件可分别写成涉及对应 $U_i$ 的事件。

令 $W_n=\sqrt n(1-M_n)$。对 $0\le x\le\sqrt n$，由命题 1.2 及 $M_n$ 的分布函数连续，
$$
\Pr(W_n>x)=\Pr(M_n<1-x/\sqrt n)
=\left(1-\frac{x^2}{n}\right)^n.
$$
固定 $x\ge 0$，最终有 $n>x^2$，由引理 1.6，右边趋于 $e^{-x^2}$。而 $x<0$ 时，$\Pr(W_n\le x)=0$。因此分布函数的极限为
$$
\lim_{n\to\infty}\Pr(W_n\le x)=
\begin{cases}
0,&x<0,\\
1-e^{-x^2},&x\ge 0.
\end{cases}
$$

若使用倍率 $n$，固定 $x\ge 0$，取 $n>x$。事件 $\{n(1-M_n)\le x\}$ 意味着至少一个 $X_i$ 达到或超过 $1-x/n$。由于单个变量的分布函数连续，每个这样的事件的概率为 $(x/n)^2$。用并集的概率不超过各项概率之和，得到
$$
0\le\Pr(n(1-M_n)\le x)\le n(x/n)^2=\frac{x^2}{n}\longrightarrow 0.
$$
所以乘 $n$ 放得太大：对任何固定的非负读数，放大后的间距落在该读数以内的概率都趋于零。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 题设给出 $n\bar F(t_n)\sim c n^{1-\beta}$。若 $\beta<1$，该量趋于无穷，命题 2.1 给出 $\Pr(M_n\le t_n)\to0$；若 $\beta=1$，该量趋于 $c$，不越界概率趋于 $e^{-c}$；若 $\beta>1$，该量趋于零，不越界概率趋于 $1$。取补集，所求越界概率的三个极限依次为 $1,1-e^{-c},0$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 对任意固定 $x>0$，充分大的 $t$ 满足 $tx\ge1$，故
$$
\frac{\bar F(tx)}{\bar F(t)}
=x^{-2}\frac{1+\log t+\log x}{1+\log t}\longrightarrow x^{-2}.
$$
对 $n$ 充分大，$c_n\ge1$，且 $\log c_n=(\log n+\log\log n-\log2)/2$。于是
$$
n\bar F(c_n)=\frac{2(1+\log c_n)}{\log n}\longrightarrow1.
$$
结合尾比，$n\bar F(c_nx)\to x^{-2}$，由命题 2.1 得 $\Pr(M_n/c_n\le x)\to e^{-x^{-2}}$（$x>0$）；$x\le0$ 时概率为零。因此这是形状指数为 $2$ 的 Fréchet 极限。

若换成 $\sqrt n$，对任意固定 $x>0$，$n\bar F(\sqrt n x)=x^{-2}(1+\tfrac12\log n+\log x)$ 趋于无穷。命题 2.1 给出 $\Pr(M_n/\sqrt n\le x)\to0$；该归一化的最大值发散到正无穷，不会留下同样的极限。尾部的幂指数虽然没改，对数因子却改变了有效尺度。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 对 $n\ge2$，解方程 $\exp(-1/(1-U_n))=1/n$，得 $U_n=1-1/\log n$。记 $d=1-t>0$，则 $w(t)=d^2$；对固定 $x$，当 $d$ 充分小时 $1-(t+d^2x)=d(1-dx)>0$。于是
$$
\frac{\bar F(t+w(t)x)}{\bar F(t)}
=\exp\!\left(-\frac{1}{d(1-dx)}+\frac1d\right)
=\exp\!\left(-\frac{x}{1-dx}\right)\longrightarrow e^{-x}.
$$
由定理 2.6，
$$
(\log n)^2\bigl(M_n-1+1/\log n\bigr)\Longrightarrow G_0 .
$$
这里右端点为 $1$，但中心离端点的距离是 $1/\log n$，比波动尺度 $(\log n)^{-2}$ 大；在归一化坐标中，右端点移向正无穷。因此有限端点与 Gumbel 极限并不矛盾。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 记 $d_n=(\log\log n+\log(4\pi))/2$，则 $b_n=s_n-d_n/s_n$、$b_n\sim s_n$，且
$$
b_n^2=2\log n-2d_n+d_n^2/s_n^2=2\log n-2d_n+o(1).
$$
所以
$$
n\bar\Phi(b_n)\sim n\frac{\phi(b_n)}{b_n}
=\frac{e^{d_n+o(1)}}{\sqrt{2\pi}\,b_n}
=\frac{s_n}{b_n}(1+o(1))\longrightarrow1,
$$
其中 $e^{d_n}=\sqrt{4\pi\log n}=\sqrt{2\pi}s_n$。对固定 $x$，用同一正态尾估计，
$$
\frac{\bar\Phi(b_n+x/s_n)}{\bar\Phi(b_n)}
=\frac{b_n}{b_n+x/s_n}
  \exp\!\left(-\frac{b_n x}{s_n}-\frac{x^2}{2s_n^2}\right)(1+o(1))
\longrightarrow e^{-x}.
$$
由命题 2.1，$s_n(M_n-b_n)$ 收敛到标准 Gumbel 分布。

若改用中心 $s_n$，则 $n\bar\Phi(s_n)\sim(\sqrt{2\pi}s_n)^{-1}\to0$，而 $\bar\Phi(s_n+x/s_n)/\bar\Phi(s_n)\to e^{-x}$。所以对每个固定 $x$，$n\bar\Phi(s_n+x/s_n)\to0$，归一化最大值的分布函数在每个有限 $x$ 处趋于 $1$。该量趋向负无穷，而不是一个非退化的 Gumbel 随机变量。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 若 $\xi\ne0$，取 $A_m=m^\xi$、$B_m=(m^\xi-1)/\xi$。则
$$
1+\xi(A_mx+B_m)=m^\xi(1+\xi x).
$$
因此在定义区间内，$\tau_\xi(A_mx+B_m)=m^{-1}\tau_\xi(x)$。等式两侧的括号符号相同，故区间外补为 $0$ 或 $1$ 后也保持所求恒等式。若 $\xi=0$，取 $A_m=1,B_m=\log m$，则 $e^{-(x+\log m)}=e^{-x}/m$。于是两种情况都得到 $G_\xi(A_mx+B_m)^m=G_\xi(x)$。若 $Y_1,\ldots,Y_m$ 独立且都服从 $G_\xi$，这正是 $(\max_iY_i-B_m)/A_m$ 的分布函数；也就是说，最大值只改变了位置与尺度，没有改变形状。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 记 $N_n$ 为越界次数。由命题 3.1，$\Pr(N_n=0)\to e^{-2}$，$\Pr(N_n=1)\to2e^{-2}$。所以
$$
\Pr(N_n\ge2)\longrightarrow 1-3e^{-2}.
$$
条件概率 $\Pr(N_n=1\mid N_n\ge1)=\Pr(N_n=1)/(1-\Pr(N_n=0))$ 的分母趋于正数，故极限为 $2e^{-2}/(1-e^{-2})=2/(e^2-1)$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 在这两个水平上，尾强度分别为 $1$ 和 $1/2$。所以不交两段的强度分别为 $1-1/2=1/2$ 和 $1/2$。由定理 3.3，各恰有一个样本的联合概率极限为 $((1/2)e^{-1/2})^2=e^{-1}/4$。

对同一个样本，记 $I=\mathbf1_{\{Z_{n,i}>0\}}$、$J=\mathbf1_{\{Z_{n,i}>\log2\}}$，则 $IJ=J$，所以 $\operatorname{Cov}(I,J)=p_n(\log2)(1-p_n(0))$。不同样本的交叉协方差为零，于是
$$
\operatorname{Cov}(N_n(0),N_n(\log2))
=n p_n(\log2)\bigl(1-p_n(0)\bigr)\longrightarrow1/2.
$$
更直接地，若不交两段的极限计数分别为相互独立的 $C_1,C_2$，则两个嵌套计数联合趋于 $(C_1+C_2,C_2)$。这个极限的协方差为 $\operatorname{Var}(C_2)=1/2$，所以确实不独立。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 对 $0<u<1$，
$$
\Pr(U_i\le u)=\Pr(X_i\ge u^{-1/\alpha})=(u^{-1/\alpha})^{-\alpha}=u,
$$
因为 Pareto 分布在该阈值没有原子。逐个样本作变换保持独立性。$X$ 越大，$U=X^{-\alpha}$ 就越小，所以 $M_{n,k}^{-\alpha}=U_{(k)}$，其中 $U_{(k)}$ 是第 $k$ 小的 $U$ 值。对固定 $t>0$ 和充分大 $n$，$n U_{(k)}>t$ 等价于落在 $[0,t/n]$ 的样本至多为 $k-1$ 个。根据命题 3.1，该次数趋于参数 $t$ 的 Poisson 分布，所以生存函数趋于 $e^{-t}\sum_{j=0}^{k-1}t^j/j!$，即形状 $k$、速率 $1$ 的 Gamma 分布的生存函数。

直接算有限样本的期望，不需要从弱收敛推矩收敛：
$$
\mathbb E U_{(k)}
=\int_0^1\Pr(U_{(k)}>u)\,du
=\sum_{j=0}^{k-1}\binom nj \int_0^1u^j(1-u)^{n-j}\,du
=\frac{k}{n+1}.
$$
最后一步用分部积分 $j$ 次可得 $\int_0^1u^j(1-u)^{n-j}du=j!(n-j)!/(n+1)!$，从而每项等于 $1/(n+1)$。故 $\mathbb E[n M_{n,k}^{-\alpha}]=nk/(n+1)$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 对 $r-c<u<r$，从均匀分布直接得到 $\bar F(u)=((r-u)/c)^\alpha$。当 $0\le y<\alpha$，
$$
\Pr\left(\frac{X-u}{(r-u)/\alpha}>y\ \middle|\ X>u\right)
=\frac{\bigl((r-u)(1-y/\alpha)/c\bigr)^\alpha}
{\bigl((r-u)/c\bigr)^\alpha}
=(1-y/\alpha)^\alpha .
$$
当 $y\ge\alpha$，相应的门槛 $u+(r-u)y/\alpha$ 至少是 $r$，故生存概率为零；当 $y<0$ 时为 $1$。这恰是形状 $\xi=-1/\alpha$ 的标准 GPD，且结论对每个所述阈值都精确成立。它的上端点是 $-1/\xi=\alpha$，对应未缩放超额不超过 $r-u$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 对 $p>0$，$Y^p=\int_0^Y p y^{p-1}dy$；由 Tonelli，
$$
\mathbb E Y^p=p\int_0^\infty y^{p-1}Q_\xi(y)\,dy .
$$
在零附近，因为 $Q_\xi\le1$，积分有限。若 $\xi<0$，生存函数有有限上端点，所有正阶矩有限；若 $\xi=0$，指数尾也给出所有正阶矩有限。若 $\xi>0$，生存函数在无穷处与 $\xi^{-1/\xi}y^{-1/\xi}$ 渐近相等，积分在无穷处有限当且仅当 $p-1-1/\xi<-1$，即 $p<1/\xi$；等号时按对数发散。

特别地，均值在 $\xi<1$ 时有限。$\xi=0$ 时直接积分得 $1$；$\xi\ne0$ 时用
$$
\int (1+\xi y)^{-1/\xi}\,dy=\frac{(1+\xi y)^{1-1/\xi}}{\xi-1}
$$
并按 $\xi<0$ 取上端点、按 $0<\xi<1$ 取无穷作为积分上限，得到 $\mathbb E Y=1/(1-\xi)$。当 $\xi\ge1$，均值发散。

阈上分布的弱收敛只控制有界连续检验函数，$y^p$ 无界，单靠它不能排除越来越少但越来越大的超额。要推出矩收敛，还需要对这些 $p$ 次幂的一致可积性或其它足够的尾部控制。

</div>

<div data-mb-solution="ch03-ex06-answer" data-mb-for="ch03-ex06">

**练习 3.6 解。** $v\mapsto r-v-v^2$ 在 $(0,1)$ 上严格递减，所以 $\mathbb P(X>r-t^{-1}-t^{-2})=\mathbb P(V<1/t)=1/t$，得到
$$
U(t)=r-t^{-1}-t^{-2},\qquad
\frac{U(tx)-U(t)}{1/t}=1-x^{-1}+\frac{1-x^{-2}}{t}
\longrightarrow D_{-1}(x).
$$
定理 3.9 给 $n(M_n-U(n))$ 依分布收敛到 $G_{-1}$，其分布函数在 $z<1$ 为 $e^{z-1}$，在 $z\ge1$ 为一。

对 $r-2<u<r$，用 $u=U(t)$ 得 $u+\sigma(u)=r-t^{-2}$。因此超过缩放后的数值一，等价于 $V+V^2<t^{-2}$。令 $v_*=(\sqrt{1+4t^{-2}}-1)/2$，它满足 $0<v_*<1/t$，因为 $V+V^2$ 严格递增，且在 $V=1/t$ 处大于 $t^{-2}$。条件 $X>u$ 意味着 $V$ 在 $(0,1/t)$ 上均匀，故所求概率为
$$
t v_*=\frac{2}{t(1+\sqrt{1+4t^{-2}})}\sim\frac1t.
$$
它在每个有限阈值 $u$ 处为正，却在 $u\uparrow r$ 时趋零。实际缩放端点为 $(r-u)/\sigma(u)=1+1/t$，逐渐靠近标准 GPD 的端点一，与推论 3.10 相符。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 当 $k=2$，以第三大的 $4$ 作门槛，两个比值为 $8/4=2$、$32/4=8$，所以 $H_{5,2}=(\log2+\log8)/2=2\log2$。当 $k=3$，门槛降为 $2$，三个比值为 $2,4,16$，故 $H_{5,3}=(\log2+\log4+\log16)/3=(7/3)\log2$。乘以 $100$ 并不改变排序，也不改变任一个“越界样本除以门槛”的比值，因此两项估计都保持原值。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 置 $G=2H_{n,2}/\xi$，由式（4.2）其密度为 $x e^{-x}$（$x>0$）。对上尾分部积分，$\mathbb P(G>x)=e^{-x}(1+x)$。所以 $\mathbb P(H_{n,2}>\xi)=\mathbb P(G>2)=3e^{-2}$。设 $q_l,q_u$ 是 $1-e^{-q}(1+q)=\delta/2$ 与 $1-e^{-q}(1+q)=1-\delta/2$ 的正解；该分布函数在正轴上严格增加，所以解唯一。区间为 $[2H_{n,2}/q_u,\,2H_{n,2}/q_l]$，不能把两个分位数的次序倒回来用。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 令 $G=kH_{n,k}/\xi$，其密度为 $x^{k-1}e^{-x}/\Gamma(k)$。对 $r>0$，负阶矩
$$
\mathbb E G^{-r}=\frac{\Gamma(k-r)}{\Gamma(k)}\quad(k>r),
$$
由直接积分得到；$k\le r$ 时零附近不可积。因为 $1/H_{n,k}=\alpha k/G$，在 $k>1$ 时均值为 $\alpha k/(k-1)$，在 $k=1$ 时发散。改成 $(k-1)/(kH_{n,k})$ 后，均值恰为 $\alpha$。只有 $k>2$ 时这个改法才有有限方差，由 $\mathbb E G^{-2}=1/[(k-1)(k-2)]$ 算得方差为 $\alpha^2/(k-2)$。这也说明小样本中先估计 $\xi$ 再求倒数并不保留原来的无偏性。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 按例 4.3，两个估计分别用前 $k$、前 $\ell$ 个独立率一指数间距变量作平均。相乘后只有共用的 $k$ 项各留下方差 $1$，因此协方差是 $\xi^2 k/(k\ell)=\xi^2/\ell$，配合两个边际方差得相关系数 $\sqrt{k/\ell}$。当 $k=20,\ell=25$，它为 $\sqrt{4/5}=2/\sqrt5\approx0.894$。这意味着两种选法的估计很接近，有相当一部分是因为它们复用了同一段随机间距，不能解读为两份独立的确认。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 当 $\rho=1/2$，$\sqrt k(k/n)^\rho=k/\sqrt n$。第一种选择让它趋于零，得到中心 $\mathcal N(0,\xi^2)$；第二种选择让它趋于 $c$，得到 $\mathcal N(-\eta c/3,\xi^2)$。第三种选择让它趋于无穷，但 $k/n\to0$，估计仍相合。在证明的表示中除以 $k/\sqrt n$：
$$
\frac{\sqrt{k}(H_{n,k}-\xi)}{k/\sqrt n}
=\frac{\xi\sqrt k(A_k-1)}{k/\sqrt n}
 +\eta\left[(k/n)T_\star\right]^{-1/2}(B_k-1)
 \xrightarrow{\mathbb P}-\eta/3 .
$$
第一项分子在概率意义下有界，第二项由 $B_k\to2/3$ 得到非零极限。因此第三种在未重心化的根号 $k$ 尺度上按 $-\eta$ 的方向发散，而非趋于一个固定均值的正态变量。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 改阈值时 $1+\xi(v-u)/\sigma=1+(1/4)4/2=3/2$。因此 $p_v=(1/5)(3/2)^{-4}=16/405$，$\sigma_v=2+(1/4)4=3$。从 $u$ 出发，$p_u/p=16$，故 $z_p=10+8(16^{1/4}-1)=18$；从 $v$ 出发，$p_v/p=256/81$，故 $z_p=14+12(4/3-1)=18$。同一水准得到同一答案，因为形状固定但门槛处概率和尺度都重新算了。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 原端点为 $u-\sigma/\xi=7$，$p_u/p=4$，所以 $z_p=3-4(4^{-1/2}-1)=5$。移到 $5$ 后，$\sigma_v=2-(1/2)(5-3)=1$，且 $p_v=(1/10)(1/2)^2=1/40$；新端点为 $5-1/(-1/2)=7$。对 $x\ge7$，生存概率本来就是零。若把负的底数硬作平方，超出端点以后反而会得到正概率，且该量随 $x$ 增大而增大，已经不能是生存函数。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 一块出现超越的概率为 $1-(99/100)^{10}$，平均等待块数是它的倒数（约 $10.46$ 块）。若要平均每 $100$ 块一次，解 $1-(1-p)^{10}=1/100$，取 $p=1-(99/100)^{1/10}$，约为 $0.001005$，而非 $0.01$。连续 $100$ 次观测，至少一次超过原水准的概率仅为 $1-(99/100)^{100}$，约 $0.634$。说平均等待 $100$ 次不能把它换成在第 $100$ 次前必然发生。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 根据式（5.2），$z_p(\xi)=u+\sigma\int_0^L e^{\xi s}ds$。只要 $L>0$，对正长度区间内的 $s>0$，被积函数就严格随 $\xi$ 增，因而积分也严格增。由均值定理，$|e^{\xi s}-1|\le|\xi|s e^{|\xi|L}$，把它乘 $\sigma$ 并积分得题设界。固定 $L$，在 $\xi=0$ 处导数为 $\sigma\int_0^L s\,ds=\sigma L^2/2$，所以一阶改变量为 $\sigma\xi L^2/2$。当 $p$ 更小时 $L$ 更大，同样的局部形状误差会以 $L^2$ 扩大其一阶水准影响；这个一阶说法没有把 $L$ 随 $|\xi|^{-1}$ 同时放大。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 频率估计为 $20/100=1/5$，超额尺度估计为 $60/20=3$，所以水准是 $8+3\log20$（约 $16.99$）。在式（5.4）中代入这两个估计，所得标准误为
$$
\frac{3}{\sqrt{20}}\sqrt{\frac45+(\log20)^2}\approx2.10.
$$
根号里的 $4/5$ 对应门槛处的频率估计噪声，$(\log20)^2$ 对应条件超额尺度的噪声；后项因外推被放大。这里的近似把形状参数已知为零、分布在门槛以上确实指数这一前提视为给定，不含检验这些前提失败时的误差。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 时间长分别为 $1/3,2/3,2/3$，高度强度分别为 $1,1/2,1/2$，所以三个均值均为 $1/3$。记后两盒的计数为 $N_B,N_C$。对指数模型，落入相应高度带的单次概率分别为 $1/(2n),1/(2n)$；在后段的同一次观测至多贡献给一个盒。故
$$
\mathbb E[z^{N_B}w^{N_C}]
=\left(1+\frac{z-1}{2n}+\frac{w-1}{2n}\right)^{n-\lfloor n/3\rfloor}.
$$
极限为 $\exp((z-1)/3)\exp((w-1)/3)$。前段观测与后段不同，$A$ 的计数和后段两盒在有限样本时就独立。所求极限概率为 $e^{-1/3}(1-e^{-1/3})^2$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 对 $x>0$ 和充分大的 $n$，$n\mathbb P(X_i/n^{1/\alpha}>x)=x^{-\alpha}$。故强度密度为 $\alpha x^{-\alpha-1}$，后半段指定高度带的计数趋于 $\operatorname{Pois}((2^{-\alpha}-4^{-\alpha})/2)$。取 $b_n=n^{1/\alpha},a_n=n^{1/\alpha}/\alpha$，则 $(X_i-b_n)/a_n=\alpha(X_i/n^{1/\alpha}-1)$。在 $1+x/\alpha>0$ 时，新归一化高度的尾强度为 $(1+x/\alpha)^{-\alpha}$，即式（6.1）所需的 $\xi=1/\alpha$ 情形。前一个计数可把两个高度端点同时改到这个新坐标后套用定理 6.1，强度不变。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 命题 6.3 给出 $S_2-S_1\sim\operatorname{Exp}(1)$，独立于 $T_1,T_2$；两个时刻独立均匀且同值概率为零，所以 $\mathbb P(T_1<T_2)=1/2$。第一个概率为 $e^{-w}/2$。又由 $S_1$ 与 $S_2-S_1$ 是独立指数变量，
$$
\mathbb P(S_2\le v)=\int_0^v e^{-s}(1-e^{-(v-s)})\,ds=1-e^{-v}(1+v).
$$
最大的两个原高度是 $\tau_\xi^{-1}(S_1),\tau_\xi^{-1}(S_2)$，差值要先分别作反变换，不能用 $S_2-S_1$ 代替。例如 $\xi=0$ 时原高度差是 $\log(S_2/S_1)$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 总盒的强度是 $1\cdot\tau_0(0)=1$，子盒的强度是 $(1/2)\tau_0(\log2)=1/4$。在总盒内给定四个点，相当于按归一化强度独立抽四个位置，每次进子盒的概率为 $1/4$。若从构造的多带出发，也可用子盒与补集的独立 Poisson 计数，除以二者之和等于四的概率得到同一二项律。答案是 $\operatorname{Bin}(4,1/4)$，恰有两个的概率为 $\binom42(1/4)^2(3/4)^2=27/128$。无条件时总点数还在随机变化，子盒计数才是 $\operatorname{Pois}(1/4)$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** $b_n+a_nx=1-(1-x/2)/\sqrt n$，故每个固定 $x<2$ 的尾强度为 $(1-x/2)^2$，是 $\xi=-1/2$ 的形式。原右端点 $1$ 正好换算成归一化端点 $2$。高度 $2-\varepsilon$ 以上的极限计数均值是 $\tau_{-1/2}(2-\varepsilon)=\varepsilon^2/4$，至少一次出现的极限概率为 $1-e^{-\varepsilon^2/4}$。直接计算，实际门槛是 $1-\varepsilon/(2\sqrt n)$，充分大的 $n$ 下单次尾概率为 $\varepsilon^2/(4n)$，因此无越界概率 $(1-\varepsilon^2/(4n))^n\to e^{-\varepsilon^2/4}$。当高度到达或超过 $2$ 时，真实尾概率已是零，不能把平方公式延伸过去。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 要求 $F_Z^3(x)=x$ 于 $0\le x\le1$，故该区间上的创新分布函数是 $x^{1/3}$，左侧取 $0$、右侧取 $1$。整块窗口扫描 $n+2$ 个创新，未见越界的概率为 $(u_n^{1/3})^{n+2}=(1-\tau/n)^{(n+2)/3}\to e^{-\tau/3}$。边际超越概率恰为 $\tau/n$，故定理 7.1 给出 $C_n\Rightarrow3K$，其中 $K\sim\operatorname{Pois}(\tau/3)$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 两窗口创新索引集的并有 $m+\min(k,m)$ 个，所以两次都不越界的概率为 $(1-s)^{m+\min(k,m)}$。令 $h=\min(k,m)$，用容斥得到
$$
\mathbb P(X_{t+k}>u\mid X_t>u)
=\frac{1-2(1-s)^m+(1-s)^{m+h}}{1-(1-s)^m}.
$$
对固定 $m,h$，分子于 $s\downarrow0$ 为 $(m-h)s+O(s^2)$，分母为 $ms+O(s^2)$，极限是 $1-h/m$。若 $k\ge m$，两索引集本来就不交，两个最大值基于独立创新，是独立变量；这时条件概率对每个 $s>0$ 都等于边际超越概率。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 对整数 $j\ge1$，事件 $W>j$ 就是前 $j$ 次观测均未越界。第一步概率为 $1-p$，每多一步在此前未超越条件下再乘 $1-qp$，故 $\mathbb P(W>j)=(1-p)(1-qp)^{j-1}$。再用 $\mathbb P(W>0)=1$，求和得到
$$
\mathbb EW=1+(1-p)/(qp).
$$
它比独立情况多 $(1-p)(1-q)/(qp)$，当 $p<1,q<1$ 时严格为正。计数均值却只用各时点的边际，各自都有越界概率 $p$，线性相加仍是 $np$，并不需要独立。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 滑动模型的极限计数为 $mK$，不可能取 $1$，所以概率趋于零。更新模型的极限要恰取 $1$，必须有唯一一个越界段且其长度为 $1$。按式（7.5），概率为
$$
e^{-\tau/m}\,(\tau/m)\,(1/m).
$$
对整数计数，分布收敛保证在单点 $1$ 的概率收敛，例如用边界不在整数格上的区间 $(1/2,3/2)$。块最大值的无越界概率对应的是计数为零。在两模型中，极限总计数为零都等价于 $K=0$，概率同为 $e^{-\tau/m}$，和单点 $1$ 的差异不矛盾。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 令 $H=-\log(1-r)>0$。式（7.2）要求 $n\,\mathbb P(X_t>u_n)\to H/\theta$，因此可以取 $u_n=(\theta n/H)^{1/\alpha}$，充分大的 $n$ 时它超过 $1$。若照独立模型取 $u_n^{\rm iid}=(n/H)^{1/\alpha}$，则真实序列在这一列门槛处的边际强度极限仍为 $H$，只是无越界概率变为 $e^{-\theta H}$；实际至少一次越界的极限概率为 $1-(1-r)^\theta<r$。两种门槛的区别在块概率，不是改写边际尾部。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** $X$ 的两个分位点为 $1/4,3/4$。$Y_n$ 在 $[-1/n,2]$ 上均匀，故其极限在 $[0,2]$ 上均匀，两个分位点为 $1/2,3/2$。由分位间距的比得 $a=(3/2-1/2)/(3/4-1/4)=2$，再用第一个分位点得 $b=1/2-2(1/4)=0$。直接从原系数取极限也得到 $2,0$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 极限各以 $1/2$ 的概率取 $0,1$。因每个 $n$ 的零点质量严格小于 $1/2$，广义中位数 $q_{F_{X_n}}(1/2)$ 一直等于 $1$；但极限的分布函数首次达到 $1/2$ 的地方是 $0$，所以 $q_{F_X}(1/2)=0$。该极限的分位函数在水平 $1/2$ 处从 $0$ 跳成 $1$，弱收敛并不保证这里的分位数连续地传过去。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 对固定 $x$ 和充分大的 $n$，$\mathbb P(M_n-\log n\le x)=(1-e^{-x}/n)^n\to \exp[-e^{-x}]$。尺度比始终是 $1$，位置差 $\log\lfloor tn\rfloor-\log n$ 趋于 $\log t$，所以 $A_t=1,B_t=\log t$。代入得到 $G(x+\log t)^t=\exp[-t e^{-x}/t]=G(x)$，确是同一条曲线的平移。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 对 $x>0$，充分大的 $n$ 使 $n^{1/\alpha}x\ge1$，此时 $\mathbb P(M_n/a_n\le x)=(1-x^{-\alpha}/n)^n\to\exp[-x^{-\alpha}]$；对 $x\le0$ 分布值均为零。$A_t=\lim(\lfloor tn\rfloor/n)^{1/\alpha}=t^{1/\alpha}$，$B_t=0$。非零半线的端点固定在 $0$，放大样本块只把有效尺度按幂放大；直接把 $t^{1/\alpha}x$ 放进极限函数也会消掉 $t$ 次方。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 取非退化 $Z\sim N(0,1)$。第一例令 $X_n=Z$、$Y_n=Z/n$，则 $X=Z$、$Y=0$ 且 $a_n=1/n\to0$；第二例令 $X_n=Z/n$、$Y_n=nX_n=Z$，则 $X=0$、$Y=Z$ 且 $a_n=n\to\infty$。一个极限退化时，两个分位点间距可能趋零，收敛型引理用于确定正的有限比例的前提就失效了。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 直接用 $\ell_t(x)=x+(\log t)/2$，指数内的 $e^{-2(x-3)}$ 被乘上 $1/t$，再取 $t$ 次方恢复原状。故 $A_t=1,B_t=(\log t)/2$。位置 $3$ 只选了这条曲线的原点：平移量取决于指数对距离的比例 $2$，不取决于原点放在哪里。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 取 $\ell_t(x)=2+t^{1/3}(x-2)$。当 $x>2$，有 $(\ell_t(x)-2)^{-3}=t^{-1}(x-2)^{-3}$，所以 $G(\ell_t(x))^t=G(x)$；当 $x\le2$，两侧均为零，因为正仿射变换固定端点 $2$。于是 $A_t=t^{1/3}$、$B_t=2(1-t^{1/3})$，形状参数 $\xi=1/3$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 取 $\ell_t(x)=4+t^{-1/2}(x-4)$。对 $x<4$，$(4-\ell_t(x))^2=t^{-1}(4-x)^2$；对 $x\ge4$，两侧的分布值仍为 $1$。故 $A_t=t^{-1/2},B_t=4(1-t^{-1/2})$。$t>1$ 时，任一点与 $4$ 的距离都缩为原来的 $t^{-1/2}$：扩大的样本量使最大值向有限上端点挪近，原点并没有无界地向右移动。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 不能。定理 9.2 的证明表明，任一非退化的极大稳定律支持至少有一端无界；正仿射改变也不会把有界的两端变成一端无界。均匀$(0,1)$ 样本的最大值则是变化着的标准化变量 $n(M_n-1)$；它的支持是 $[-n,0]$，并非固定有界区间。对固定 $x\le0$，当 $n$ 足够大时分布值为 $(1+x/n)^n\to e^x$，而对 $x>0$ 分布值为 $1$，所以极限有有限上端点 $0$ 与无界左端，完全符合反 Weibull 型。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 直接代入得 $1+\xi\ell_t(x)=t^\xi(1+\xi x)$，所以有效域及其外部各自保持。有效域内，将左边取 $-1/\xi$ 次幂给 $t^{-1}(1+\xi x)^{-1/\xi}$，在 $G(\ell_t(x))^t$ 中抵消 $t$；域外相同的 $0$ 或 $1$ 值也不改变。再由 $t^\xi=e^{\xi\log t}$ 得 $t^\xi\to1$、$(t^\xi-1)/\xi\to\log t$，所以 $\ell_t(x)\to x+\log t$，恰为标准 Gumbel 的变换。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 取 $U=1-X^{-\alpha}$，则对 $0<u<1$，$\Pr(U\le u)=\Pr(X\le(1-u)^{-1/\alpha})=u$。令 $Y=(-\log U)^{-1}$，对 $y>0$，$Y\le y$ 等价于 $U\le e^{-1/y}$，故 $\Pr(Y\le y)=e^{-1/y}$。原始端点值 $X=1$ 的概率为零，不影响公式。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 此阈值上 $e^{-1/x}=1/2$，容斥给共同越界概率 $1-2(1/2)+2^{-3/2}=2^{-3/2}$。除以单边越界率 $1/2$ 得 $2^{-1/2}$。阈值无限增加时，条件概率由 (10.4) 趋于 $2-3/2=1/2$，并不等于这个有限阈值结果。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 齐次性给 $G(nx,ny)=e^{-V(x,y)/n}$，所以 $n(1-G(nx,ny))\to V(x,y)$。$G(nx,ny)$ 是两边都不超过各自阈值的概率，其补集是至少一边超过。因此 $V$ 记录的是联合稀有事件的并集强度，而非交集强度。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 若 $\theta=2$，同阈值双越界在阈值 $nc$ 的概率为 $O(n^{-2})$，其中 $c=\min(x,y)>0$。异阈值双越界是该事件的子集，故乘 $n$ 后仍趋零。两个边际越界各乘 $n$ 后趋于 $1/x,1/y$，容斥得 $n(1-G(nx,ny))\to1/x+1/y$。由题 10.3，这就是 $V(x,y)$，于是联合分布分解为两个边际乘积，证明独立。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 若 $Y_1=Y_2=Z$，则两边都不超越恰是 $Z\le\min(x,y)$。因此 $V(x,y)=1/\min(x,y)=\max(1/x,1/y)$，$\theta=1$。在任何正阈值上，给定第一边超过，第二边也必超过，所以条件概率恒为 $1$，不必等到极限。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** $\min(a,b)=2/5$，故 $\theta=8/5$，同阈值共同越界系数为 $2/5$。在 $(2,1)$ 有公共项 $\max(1/5,3/5)=3/5$，各自项为 $(3/5)/2=3/10$ 以及 $2/5$，相加得 $V=13/10$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 取同阈值方向 $(x,y)=(1,1)$ 时两模型的系数都是 $\min(a,b)=1/4$。取异阈值 $(1,2)$ 时，第一个模型为 $\min(1/4,3/8)=1/4$，第二个为 $\min(3/4,1/8)=1/8$。这也和两模型各自的 $1/x+1/y-V(x,y)$ 一致，即 $3/2-5/4=1/4$、$3/2-11/8=1/8$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 三列的较大权重分别为 $1/2,1/3,1/2$，所以 $\theta=4/3$，共同尾系数 $2-\theta=2/3$。在 $(1,2)$，逐列较大者为 $\max(1/2,1/12)=1/2$、$\max(1/3,1/6)=1/3$、$\max(1/6,1/4)=1/4$，总和为 $13/12$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 单次两种选择分别给 $1/2$ 与 $1/4$，所以概率为 $(3/10)(1/2)+(7/10)(1/4)=13/40$。极限指数系数为 $2-\eta=17/10$，在同一阈值上概率是 $2^{-17/10}$。指数函数严格凸，因此混合指数值的平均严格大于在平均参数处的指数值，两者不等。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 在 (11.1) 取 $a=b=2-\theta$，两权重都落在 $[0,1]$，并由 (11.3) 得指定系数。如果 $1<\theta\le2$，还可固定 $a=2-\theta$，另取 $b\in[2-\theta,1]$，最小值不变，故系数相同；当 $1<\theta<2$ 时，异阈值上的比较式可能变化。$\theta=2$ 时虽然权重不唯一，联合分布始终独立。另一端点 $\theta=1$ 在这个两权重族里迫使 $a=b=1$，不应声称这个端点也允许任意更换权重。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**12.1** 对两个端点各放质量一，有 $\ell(u,v)=u+v$、$A(t)=1$；联合分布为 $\exp(-1/x)\exp(-1/y)$，所以独立。若在 $1/2$ 放质量二，便有 $\ell(u,v)=\max(u,v)$、$A(t)=\max(t,1-t)$；联合分布等于 $\exp(-1/\min(x,y))$，正好是把同一个单位 Fréchet 随机变量放进两个坐标的分布。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**12.2** 两个谱位置之和为一，且总质量二，因此两边际矩条件都成立。因被积函数在 $t=w$ 时换支，$t\le1/4$ 时两项都取 $(1-t)w$，和为 $1-t$；当 $1/4\le t\le3/4$，两项分别为 $(3/4)t$ 和 $(3/4)(1-t)$，和为 $3/4$；当 $t\ge3/4$，两项都取 $t(1-w)$，和为 $t$。所以 $\theta=2A(1/2)=3/2$，同阈值上尾依赖系数为 $2-\theta=1/2$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**12.3** $A''=2\alpha\ge0$，故凸；有 $0\le\alpha t(1-t)\le\min(t,1-t)$，所以 $A$ 在所要求的两个界之间。内部谱的密度为 $2\alpha$；又 $A'_+(0)=-\alpha$、$A'_-(1)=\alpha$，两个端点各有质量 $1-\alpha$。于是总质量为二；由 $\chi=2-2A(1/2)$ 得 $\chi=\alpha/2$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**12.4** 交换 $X,Y$ 等价于把每场冲击的方向 $w$ 换成 $1-w$，因此对称谱给可交换性。反之若联合律可交换，则反射谱和原谱产生同一个联合指数，进而产生同一个 $A$；由谱的唯一性，两谱相同。例中的总质量二，且 $\int wH(dw)=(4/3)(3/4)=1$，故另一边际矩也为一。它在 $0$ 有正原子、在 $1$ 没有，不能对称。其 $A(t)=1-t/3+(4/3)(t-3/4)_+$；故 $A(1/4)=11/12$ 而 $A(3/4)=3/4$，也直接见出方向差异。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**12.5** 越过任一阈值的强度是两项最大值之和：
$$
\max(1/8,3/4)+\max(3/8,1/4)=9/8.
$$
若同一个冲击要两个都过，则径向阈值必须满足较高的那项要求，积分得到两个门槛强度的较小者；所以强度为 $1/8+1/4=3/8$。强度 $3/8$ 不是概率，至少发生一个这样冲击的概率为 $1-e^{-3/8}$。而两个坐标的最大值也可能由不同冲击分别推过门槛，真实共同越界还要计这些情形；用容斥可直接得 $1-e^{-1/2}-e^{-1}+e^{-9/8}$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**13.1** $p=2$，谱密度化为 $[(1-t)^2+t^2]^{-3/2}$。它是
$$
A'_\alpha(t)=(2t-1)/\sqrt{(1-t)^2+t^2}
$$
的导数，故积分等于 $A'_\alpha(1)-A'_\alpha(0)=1-(-1)=2$，且两端无点质量。极值系数 $2^\alpha=\sqrt2$，所以 $\chi=2-\sqrt2$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**13.2** 对任意非负 $u,v$，取最大的坐标得到下界 $\max(u,v)$，用两个坐标都不大于最大值给上界 $2^\alpha\max(u,v)$。所以 $\ell_\alpha(u,v)\to\max(u,v)$，联合分布函数收敛到 $\exp[-1/\min(x,y)]$；该分布函数对正阈值连续，正是同一 Fréchet 量的两份复制。对固定 $0<t<1$，$A_\alpha(t)$ 随 $\alpha$ 严格递增：若 $p>q\ge1$，将 $(t,1-t)$ 除以其 $q$ 范数，两分量都严格小于一，$p$ 次幂之和因此严格小于 $q$ 次幂之和一。换回 $\alpha=1/p$ 即得方向。端点始终为一，只看端点不能识别参数。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**13.3** 方向读数是每对较小值的两倍，依次为 $2,1,2,2$，所以 $T_n=7$。自由正率的最大似然值为 $4/7$，无偏改写为 $3/7$。$t=1/2$ 时合法范围是 $[1/2,1]$，故将 $3/7$ 投影到范围后得 $1/2$。无偏改写偶尔落到合法范围之外并不矛盾，它描述重复样本上的期望，不是对每份样本加的约束。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**13.4** 在 $n=2$ 时 Gamma 密度在零附近与正的常数乘 $u$ 同阶，因此 $u^{-1}$ 仍可积，且 $\widetilde a=1/T_2$ 从定理已有期望 $a$。但 $u^{-2}$ 乘密度后与 $u^{-1}$ 同阶，不可积，所以方差无穷。$n=1$ 时密度在零附近趋向正数 $a$，此时连 $u^{-1}$ 的期望都发散。远处的指数衰减不影响这些由零附近引起的判定。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**13.5** 第十二章练习 12.2 给一条中段等于 $3/4$ 的曲线 $A_1(t)=\max(1-t,3/4,t)$，故 $A_1(1/4)=3/4$。取另一条 $A_2(t)=\tfrac12+\tfrac12\max(1-t,t)$；这是独立和完全同向两条合法凸曲线的等权平均，仍满足上下界。它同样有 $A_2(1/2)=3/4$，但 $A_2(1/4)=7/8$。两者的同阈值上尾依赖系数都为 $1/2$，不同方向上的联合分布却不同。

</div>

## 第十四章　一次越界可能留下多条读数，怎样只数事件一次

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**14.1** 取 $m=0$，锚与越界同义。每个位置超过 $1-3/n$ 的概率为 $3/n$，所以锚数是 $\operatorname{Bin}(n,3/n)$，趋于 $\operatorname{Pois}(3)$。最大值不过阈值的概率恰为 $(1-3/n)^n$，趋于 $e^{-3}$，也等于极限锚数取零的概率。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**14.2** $h=2$ 时前一个锚要求第二个位置没有越界，故不能共存，联合概率零当然不超过 $p_n^2$。$h=3,4$ 时两点的原越界独立，锚是原越界的子事件，联合概率至多 $p_n^2$；但锚窗口的间距分别为 $1,2$，不能由 $m$-依赖推出锚独立。$h=5$ 时窗口距离为 $3>2$，两个锚事件独立，联合概率恰为 $b_n^2\le p_n^2$。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**14.3** 保留块数不超过 $n/\ell_n$，空出的间隔每段六格，尾部至多 $\ell_n+6$ 格，所以丢掉位置数不超过 $6n/\ell_n+\ell_n+6=O(\sqrt n)$。每处有锚的概率不超过 $C/n$，直接作并集得到 $O(n^{-1/2})$。每块两锚及以上的概率不超过 $\binom{\ell_n}2p_n^2$，乘块数 $n/\ell_n$ 后不超过 $C^2\ell_n/(2n)=O(n^{-1/2})$。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**14.4** 平移一步交换两个相位：$U=0$ 变成 $U'=1$；$U=1$ 变成 $U'=0$，同时把创新下标平移一格。创新序列的联合律对下标平移不变，两个相位又等概率，所以整体严格平稳。相距至少二的两位置在任何相位都取两个不同下标的 $Y$，条件联合律不随相位变，因而两值独立。但对任意偶数 $t$，事件 $X_t=X_{t+1}$ 几乎必然等价于 $U=0$（不同的连续创新几乎不会相等）。远处偶数 $s$ 的同类事件是同一个相位事件，两者相关，无论 $|s-t|$ 多大。因此不满足任何有限范围的两族独立。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**14.5** 单点不越界当且仅当 $m+1$ 个创新都不越界，故 $p_n=1-(1-s_n)^{m+1}$。要让时刻零成为锚，时刻 $1,\ldots,m$ 对应的创新并集 $\{1-m,\ldots,m\}$ 都得不超过阈值；于是时刻零的窗口里只剩 $Y_{-m}$ 可能越界，且它必须越界。由独立性，$b_n=s_n(1-s_n)^{2m}$。当 $m=0$ 同式按空乘积理解。尾概率趋零时，$b_n/p_n\to1/(m+1)$，下界恰被取到。

</div>

## 第十五章　知道有几场高浪以后，怎样数出每场的读数

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**15.1** 平方后的权重为 $1,1/4$，所以 $S=5/4$、$\theta=4/5$。公式 (15.2) 给 $\lambda_1=(3/4)\tau/(5/4)=3\tau/5$，$\lambda_2=(1/4)\tau/(5/4)=\tau/5$。总簇强度为 $4\tau/5$；归一以后，大小一、二的概率是 $3/4,1/4$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**15.2** 两个可能留下越界的偏移为 $0,2$，距离二不超过 $m=3$，仍归入同一簇，无须相邻每步都越界。权重排序为 $(3,2,0,0)$ 且 $S=5$，所以 $\lambda_1=\tau/5,\lambda_2=2\tau/5$，其余为零。极限均值是 $\lambda_1+2\lambda_2=\tau$，与边际越界次数的极限期望一致。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**15.3** 两组权重的最大值都是一，总和都是二，所以 $\theta=1/2$。第一组的强度为 $\lambda_1=\lambda_3=\tau/4,\lambda_2=0$，第二组只有大小二，$\lambda_2=\tau/2$。第一组的总越界数取一要求恰有一个大小一的簇且没有其他簇，概率为 $(\tau/4)e^{-\tau/2}$；第二组的总数只能取偶数，取一的概率是零。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**15.4** 用独立 Poisson 表示 $C=N_1+2N_2+3N_3$，均值 $0.7+2(0.2)+3(0.1)=1.4$，方差 $0.7+4(0.2)+9(0.1)=2.4$。取零当且仅当三个 Poisson 计数都为零，概率 $e^{-(0.7+0.2+0.1)}=e^{-1}$。总簇强度是一；边际越界强度等于总越界均值 $1.4$，所以极值指数 $1/1.4=5/7$。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**15.5** 整段的强度 $\lambda_1=1.8,\lambda_2=0.6$，每半段的相应强度是 $0.9,0.3$，两个半段的极限独立。前半无越界的概率为 $e^{-1.2}$。后半恰两条要么一个大小二、无大小一，要么两个大小一、无大小二；合计 $e^{-1.2}(0.3+0.9^2/2)$。相乘，极限概率为 $0.705e^{-2.4}$。簇跨半段边界的事件已由正文的边界估计排除在极限之外。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** $\rho=0$ 时，二元密度分解，联合尾严格等于 $\bar\Phi(u)^2$。用 (16.1) 得 $\bar\Phi(u)^2\sim (2\pi u^2)^{-1}e^{-u^2}$，与 (16.2) 的常数、幂、指数都相同。条件超额的两边各趋于均值一的指数律；Pareto 共同尾恰为 $t^{-2}$，所以 $\eta=1/2$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** $\rho=1/2$ 时 $\eta=3/4$，共同尾为正常数乘 $t^{-4/3}(\log t)^{-1/3}$ 的等价式。除独立的 $t^{-2}$ 后，增加的 $t^{2/3}$ 压过对数衰减，比值趋于无穷。$\rho=-1/2$ 时 $\eta=1/4$，共同尾等价于正常数乘 $t^{-4}\log t$；除以 $t^{-2}$ 得正常数乘 $t^{-2}\log t$，趋零。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** 这个条件概率是两个联合超越概率的比，不是各自无条件超额的概率乘积。按定理 16.1 取 $a=1,b=3,1+\rho=3/2$，极限为 $\exp[-(1+3)/(3/2)]=e^{-8/3}$。用命题 16.3 也可交叉核对：两个指数极限分别从 $1$ 与 $3$ 向上的生存概率相乘，得到同一数值。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** 各自对数的主要项是 $-u^2/(1+\rho)$；常数和 $-2\log u$ 除以 $u^2$ 都无影响。因此 $\lim u^{-2}\log[J_{1/4}(u)/J_{-1/4}(u)]=1/(3/4)-1/(5/4)=8/15$。两模型上尾依赖系数却同为零，不能用那个系数看到这种指数尺度上的差。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** $X+Y$ 的方差为 $2(1+\rho)$，而共同越界必然使和大于 $2u$，所以联合尾至多 $\bar\Phi(\sqrt{2/(1+\rho)}\,u)$。由 (16.1)，这个上界等价于正常数乘 $u^{-1}e^{-u^2/(1+\rho)}$；而 (16.2) 有 $u^{-2}$。两者的比是正常数乘 $u$ 的等价式，趋于无穷。把角点的两个约束放松成一个斜半平面确实会漏掉另一方向的积分宽度。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解答。** $b_n^2(1-\rho_n)=b_n^2/\log n\to2$，于是 $\lambda=1$。对角极值系数为 $2\Phi(1)\approx1.683$，极限上尾依赖系数为 $2-2\Phi(1)\approx0.317$。这两个数字描述的是行最大值极限的依赖，不是一个固定 $n$ 的正态对在任意高阈值处的系数。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解答。** 第一种的 $(1-\rho_n)\log n$ 趋零，故 $\lambda=0$ 且同步；第二种此乘积为 $\sqrt{\log n}\to\infty$，故极限独立；第三种固定在 $1/3$，乘积为 $(2/3)\log n\to\infty$，也独立。门槛在边际上变动的关键范围是 $1/b_n$，需要 $1-\rho_n$ 降到约 $b_n^{-2}$ 才能在条件概率 (17.3) 内压住相对的均值漂移。仅有 $\rho_n\to1$ 不保证进入这个窗口。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解答。** 指数函数两个参数为 $1+(2-0)/2=2$、$1+(0-2)/2=0$，所以 $V_1(0,2)=\Phi(2)+\tfrac12 e^{-2}$，极限概率是 $\exp[-\Phi(2)-\tfrac12e^{-2}]$。第一项对应第一坐标门槛 $x$ 附近的读数及另一个较高门槛 $y$；第二项把两个角色颠倒，门槛差的符号随之翻转。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解答。** 对角不越界概率为 $\exp[-\theta_\lambda e^{-x}]$，令其为 $\alpha$，有 $x=\log\theta_\lambda-\log(-\log\alpha)$。同步时 $\theta_0=1$，独立时 $\theta_\infty=2$，后一门槛在 $x$ 刻度上高 $\log2$，即在未标准化原门槛上高 $(\log2)/b_n$。如果错误地当成独立，会为同步情形留出不必要的门槛裕量。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解答。** 两边际超越乘 $n$ 的极限各为 $e^{-x}$，其并集乘 $n$ 的极限为 $2\Phi(\lambda)e^{-x}$，所以交集乘 $n$ 的极限是 $2[1-\Phi(\lambda)]e^{-x}$。除以第一边际概率得条件极限 $2[1-\Phi(\lambda)]$。但固定任一个 $n$ 后把公共阈值升到无穷，由定理 16.1 得到零。两个先后次序不能互换；前一个用的是正在移近一的相关系数。

</div>


## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

对 $\log U$ 按对数尺度求导得 $t(\log U)'(t)=\xi-\eta\rho t^{-\rho}$，所以 $a=-\eta\rho$、$B=-\eta\rho/(1+\rho)$。当 $\eta>0$ 时，有限门槛之后的斜率在主要区域低于渐近斜率；每段比值的对数差相对纯幂律减少，Hill 的主要偏差是负值 $B(k/n)^\rho$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

余项的原式是 $b\int_t^{ty} s^{-1-\rho-\delta}\cos(\log s)\,ds$。用余弦绝对值不超过一，得
$$
|r(t,y)|\le |b|\int_t^\infty s^{-1-\rho-\delta}ds
=\frac{|b|}{\rho+\delta}t^{-\rho-\delta}.
$$
上界不含 $y$，所以即使 $y=y_t$ 趋于无穷也成立。若只对每个固定的 $y$ 知道点态余项，不能直接得到这一堂用于外推的统一结论。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

在 (18.3) 中取 $q=1,2$，得到
$$
\mathbb EP_\star=\frac{k+1}{n+1},\qquad
\operatorname{Var}(P_\star)=\frac{(k+1)(n-k)}{(n+1)^2(n+2)}.
$$
以 $h_n=k/n$ 归一后，均值与一的差为 $(n-k)/[k(n+1)]\le1/k$，方差至多 $(k+1)/k^2$。再乘 $\sqrt{k}$，其二阶矩不超过 $(k+1)/k+1/k$，有界。这不仅说明相对误差趋零，也给出它是 $O_{\mathbb P}(k^{-1/2})$ 的速率，能够和 Hill 的抽样误差放在同一个尺度上比较。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

这时 $B=a/(1+\rho)=1$，代入 (18.5) 得 $k_*=2^{-1/3}n^{2/3}$，可按需要取相邻整数。由最优点的一阶条件，$\xi^2/k_*=2\rho B^2(k_*/n)^{2\rho}=2B^2(k_*/n)^{2\rho}$，所以方差项是偏差平方的两倍。平衡的含义是主项导数相抵，而不是要求两个主项本身相等。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

两主项的比率（偏差平方除以方差）为
$$
\frac{B^2}{\xi^2}\,\frac{k^{2\rho+1}}{n^{2\rho}}.
$$
若 $k/n^{2\rho/(2\rho+1)}\to0$，比率趋零，方差主导；若它趋于无穷，则偏差平方主导。后一情形 $\sqrt{k}h_n^\rho\to\infty$。用证明中的分解除以 $h_n^\rho$，有 $N_n/h_n^\rho=o_{\mathbb P}(1)$（因为中心项标准差是 $\xi/\sqrt k$），且 $e_n/h_n^\rho\to0$ 于概率，故 $(H_{n,k}-\xi)/h_n^\rho\to B$。再乘发散的 $\sqrt{k}h_n^\rho$，得根号 $k$ 误差沿 $B$ 的符号方向依概率趋于正或负无穷。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

外推倍率为 $d_n=0.01/0.0001=100$，分位估计为 $2\cdot100^{0.5}=20$。只改斜率，起点保持不动，估计之比为 $100^{0.6-0.5}=100^{0.1}\approx1.585$，新的估计约 $31.70$。因此斜率相差 $0.1$ 不等于分位数只相差原尺寸的 $10\%$。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

$h_n\sim n^{-0.6}$，所以 $d_n=h_n/p_n\sim n^{0.6}$，$L_n=0.6\log n+o(1)$。它除以 $\sqrt{k}\sim n^{0.2}$ 后趋零。又 $\sqrt k h_n^\rho\sim n^{0.2} n^{-0.3}=n^{-0.1}\to0$，故 $\ell=0$，(19.4) 的正态极限为 $N(0,\xi^2)$。外推距离比 $\sqrt k$ 小，因此 $\widehat q_n/q_n\to1$ 于概率。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

此时 $d_n=e^{c\sqrt k}$，所以 $L_n/\sqrt k=c$。由定理 19.2，$\log(\widehat q_n/q_n)$ 的极限为 $N(0,c^2\xi^2)$，取指数给 $\exp(c\xi Z)$，其中 $Z\sim N(0,1)$。这个对数正态分布不是集中于一的常数；尾指数误差本来只有 $k^{-1/2}$ 量级，却被 $c\sqrt k$ 的对数距离放到常数量级。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

最后一项 $\log U(T_nd_n)-\log U(T_n)-\xi L_n$ 对所有 $n$ 恰为零。第一项是 $\xi\log(T_\star/T_n)$，只依赖随机门槛；第二项为 $L_n(H_{n,k}-\xi)$，且 $H_{n,k}$ 在精确 Pareto 模型中只用到门槛以上的独立指数间距，与门槛独立（定理 4.2）。所以对抽样前指定的 $k,p_n$，两项独立。其随机阶分别为 $O_{\mathbb P}(k^{-1/2})$ 与 $O_{\mathbb P}(L_n k^{-1/2})$，若 $L_n\to\infty$，经第二项的尺度归一后第一项消失。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

对数半宽为 $1.96\cdot0.5\cdot\log(20)/10\approx0.294$，所以乘法因子约为 $e^{-0.294}\approx0.746$ 与 $e^{0.294}\approx1.341$；端点约为 $74.6,134.1$。若 $B\ell\ne0$，当把对数误差除以 $H_{n,k}L_n/\sqrt k$ 后，极限为 $N(B\ell/\xi,1)$，而不是以零为中心。固定半宽的对称区间此时覆盖趋于 $\Phi(z-B\ell/\xi)-\Phi(-z-B\ell/\xi)$，不等于名义的 $1-\alpha$。保持原来的宽度，不会把一个移位的误差分布移回零。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解答。** 两个坐标都取门槛零时，引理证明中的混合坐标导数积分恰是二维边界密度，没有额外坐标要放宽。把相关 $\rho$ 当参数，导数为 $1/(2\pi\sqrt{1-\rho^2})$。零相关时概率 $1/4$，从 $0$ 积到 $r$ 得 $1/4+\arcsin(r)/(2\pi)$；$r=1/2$ 给 $1/3$，$r=-1/2$ 给 $1/6$。两个端点也可由连续性得到。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解答。** 平移 $h$ 个单位只把整条路径乘 $(-1)^h$，而 $Z$ 与 $-Z$ 同律，故任意有限维分布不变。$r(k)=(-1)^k$。在 $n\ge2$ 时同时出现 $Z,-Z$，所以最大值恒为 $|Z|$；$u_n(x)\to\infty$，不过线概率趋一，不是 $\exp(-e^{-x})$。相关符号交替并不能抵消这种共同随机性，因为所有位置只依赖同一个随机变量。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解答。** 要求 $0<\eta<2/(1+\delta)-1$。当 $\delta=1/3$，上界为 $1/2$，$\eta=1/2$ 恰使 $n$ 的幂为零，但对数项仍增长，不能用；可选 $1/4$。当 $\delta=9/10$，上界为 $1/19$，$1/2$ 已远超允许范围，可选 $1/40$。这一步只需要某个小的正 $\eta$，强相关的上界越接近一，允许粗略处理的短段就越短。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解答。** 偶数位置占比趋于 $1/2$，而 $r(k)=(-4/5)^k$ 满足 Berman 条件；对子集统一的比较给用 $u_n(x)$ 时概率趋于 $\exp[-e^{-x}/2]$。若用 $m=\lfloor n/2\rfloor$ 作为门槛下标，隔日序列自身的相关为 $(16/25)^k$，仍满足同一条件，故不过线概率趋于 $\exp(-e^{-x})$。差别来自门槛对应的观察件数变了，不是相关需要额外乘一个安全系数。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解答。** 对 $[-u,u]^n$，在 $i,j$ 两个坐标分部积分后得到 $(u,u),(u,-u),(-u,u),(-u,-u)$ 四个角点的带符号边界项。逐个取绝对值并松开其余坐标，每个二元密度项仍由引理中的同一上界控制，因为边界平方和始终 $2u^2$。因此总误差至多是原同一上界的四倍，短长两段估计仍给 $o(1)$。独立向量下，全部绝对值不过线概率是 $(1-2\bar\Phi(u_n(x)))^n\to\exp(-2e^{-x})$，于是同为原序列的极限。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解答。** 此时 $c=1/2$，所以在 $G=1,x=0$ 下强度是 $e^{-1/2+\sqrt{1}}=e^{1/2}$。如果错误地把独立部分改成 $\varepsilon_i$，只是门槛少掉 $\sqrt{q_n}$，换算成 $b_n^{-1}$ 单位就是向下位移 $1$，尾强度会变成 $e^1$。遗漏的是整体边际仍为标准正态这一约束下的方差修正，恰会漏掉 $e^{-1/2}$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解答。** 记 $M_n^\varepsilon=\max_i\varepsilon_i$，独立极值极限给 $M_n^\varepsilon-b_n=O_{\mathbb P}(1/b_n)$。故
$$
\max_iY_{n,i}-\sqrt{1-q}\,b_n
=\sqrt q\,G+\sqrt{1-q}(M_n^\varepsilon-b_n)
\ \Rightarrow\ N(0,q).
$$
而 $u_n(x)-\sqrt{1-q}\,b_n=(1-\sqrt{1-q})b_n+x/b_n\to+\infty$，逾越原独立门槛的概率趋零。固定相关与对数临界相关的中心、缩放都不同。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解答。** 写 $m=a e^{-x}$。标准正态矩生成函数给 $\mathbb EW=1,\mathbb EW^2=e^{2c}$，所以由全期望和全方差，混合计数均值为 $m$，方差为 $m+m^2(e^{2c}-1)$。当 $m>0,c>0$，由于 $e^{-m w}$ 严格凸、而 $W$ 非常数，无越界概率 $\mathbb E e^{-mW}$ 大于 $e^{-m}$。当 $a=0$ 时计数恒零，两者相等；$c=0$ 时也相等。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解答。** 令 $m_\ell=a_\ell e^{-x_\ell}$。给定 $W$ 后两个 Poisson 计数独立，条件协方差为零；条件均值分别是 $m_1W,m_2W$，故不条件协方差是 $m_1m_2(e^{2c}-1)$。当 $c=0$，共同项等于常数，两个计数独立；当 $c>0$ 且 $m_\ell>0$，协方差严格为正，所以依赖仍然存在，哪怕两个时间窗没有重叠。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解答。** 仍以 $Y$ 超过 $(1+\zeta)\log k$ 给下界、低于 $(1-\zeta)\log k$ 的部分给忽略指数上界。乘 $(\log k)^\alpha$ 后，$e^{-k^\zeta}$ 那项消失，下上极限分别被 $d^\alpha/(1+\zeta)^\alpha$、$d^\alpha/(1-\zeta)^\alpha$ 夹住。令 $\zeta\downarrow0$，得 $r(k)\sim d^\alpha/(\log k)^\alpha$。$\alpha>1$ 时 Berman 乘积趋零，$\alpha=1$ 时临界常数为 $d$，$0<\alpha<1$ 时乘积发散，本章定理未给这个区域的极限。

</div>


## 第二十二章

[返回本章](22_heavy_tail_pareto_ar_tail_process.md)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

$E Z_t=\int_0^\infty\Pr(Z_t>u)\,du$ 的 $[1,\infty)$ 部分为 $\int_1^\infty u^{-1/2}\,du=\infty$。另一方面 $\Pr(Z_{t-j}>a^{-j/2})=a^{\alpha j/2}$ 可求和，所以除了有限项，$a^jZ_{t-j}\le a^{j/2}$，即使全体冲击没有均值也给出几乎必然的收敛。此时 $r=(1/4)^{1/2}=1/2$、$\sqrt a=1/2$、$a^{\alpha/2}=1/\sqrt2$，所以可取 $K=\sqrt2/(1-1/\sqrt2)=2+2\sqrt2$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

各项越界的概率为 $wr^j$。一项和为 $w/(1-r)$；两项交和为
$$
 w^2\sum_{i<j}r^{i+j}={w^2r\over(1-r)(1-r^2)}.
$$
三项交和不超过 $w^3(\sum_j r^j)^3/6$。两项 Bonferroni 给下界，三项给上界，先做有限并再取极限，故
$$
 \Pr(M_0>u)={w\over1-r}-{w^2r\over(1-r)(1-r^2)}+O(w^3).
$$
定理 22.2 只把和超过而最大项未超过的概率控制为 $o(w)$，它仍可能比 $w^2$ 大或有同阶贡献，因而此展开不能直接转给 $X_0$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

$r=1/2$。$Y_{-1}=2Y\,1_{\{J\ge1\}}$，而 $Y_1=Y/2$。过去超过 $1$ 或 $2$ 都等价于 $J\ge1$（$Y>1$ 几乎必然），概率均为 $1/2$。将来超过 $1$ 需 $Y>2$，概率 $1/2$；超过 $2$ 需 $Y>4$，概率 $1/4$。四个阈值处对应的极限变量没有点质量，因此条件联合弱收敛给所列事件概率收敛。按题目顺序为 $1/2,1/2,1/2,1/4$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

在条件极限中 $Y_0=Y\ge1$，所以以当前值相除是连续映射；得到 $(Y_{-1}/Y,Y_1/Y)=(a^{-1}1_{\{J\ge1\}},a)$。它以概率 $1-r$ 取 $(0,a)$，以概率 $r$ 取 $(a^{-1},a)$。前一坐标非零时说明主导冲击最迟在上一期已经发生；后一坐标无论年龄怎样，极限都显示同一衰减率 $a$，不能单凭它读年龄。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

相邻条件越界概率极限为 $r=a^\alpha$。因此 $a=(1/9)^{1/2}=1/3$，$c_a=1/(1-1/9)=9/8$。极限年龄 $J$ 的尾为 $\Pr(J\ge k)=r^k$，所以至少两期的概率是 $1/81$。边际与条件概率合用定出衰减参数，边际指数本身做不到。

</div>

## 第二十三章

[返回本章](23_pareto_ar_geometric_clusters_and_poisson_counts.md)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

$r=(1/2)^2=1/4$，$\theta=3/4$，簇率 $\lambda=(3/4)\cdot4=3$。总数为零需要无簇，概率 $e^{-3}$；总数为一需要恰有一簇且大小为一，概率 $3e^{-3}(3/4)=(9/4)e^{-3}$。均值为 $\lambda/\theta=4$，方差为 $\lambda E L^2=3(1+1/4)/(3/4)^2=20/3$。均值为四时，独立到达的极端冲击期望只有三次。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

给定 $K=j$，$k$ 写成 $j$ 个有序正整数和有 $\binom{k-1}{j-1}$ 种，每种的概率为 $\theta^j r^{k-j}$。因此
$$
 \Pr(S=k)=e^{-\lambda}\sum_{j=1}^k{\lambda^j\over j!}\binom{k-1}{j-1}\theta^j r^{k-j}.
$$
$k=2$ 时，一簇大小二给 $e^{-\lambda}\lambda\theta r$；两簇各大小一给 $e^{-\lambda}\lambda^2\theta^2/2$。$k=0$ 对应无簇，概率是 $e^{-\lambda}$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

入窗贡献的期望为 $\sum_{t=1}^n \sum_{i\le0}p_n r^{t-i}=(p_n/(1-r))\sum_{t=1}^n r^t=p_n r(1-r^n)/(1-r)^2$。出窗均值为 $\sum_{i=1}^n \sum_{t>n}p_n r^{t-i}=(p_n/(1-r))\sum_{i=1}^n r^{n+1-i}$，值相同。虽然预期的有符号边缘差为零，两个事件并不相同；例如索引 $\le0$ 没进窗的事件有正概率，且与末时刻冲击超到 $u_n/a$ 独立，后者使其有至少一项出窗。故不能逐路径抵消。可用两者均值之和控制绝对边界误差。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

两段长比例为 $s,1-s$，各段计数零当且仅当其极限簇数为零，故所求概率为
$$
 e^{-\theta\tau s}\big(1-e^{-\theta\tau(1-s)}\big).
$$
原来同一次冲击有可能跨过切口，所以不能直接把原计数当成独立。推论 23.3 的比较将整簇分配给其真正到达的段，跨切口的贡献误差概率趋于零；分段后所依赖的冲击索引不交，所以可以用独立极限取乘积。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

$\theta=1/2$。按冲击抽取时 $\Pr(L=2)=\theta r=1/4$，平均 $1/\theta=2$。按越界时刻抽取时 $\Pr(J+L=2)=2\theta^2r=1/4$，这一格概率碰巧相同（这里长度二恰等于原均值），但总体分布不同。$E(J+L)=r/\theta+1/\theta=3$；也可用大小偏置的公式 $E L^2/E L=3$。例如两种视角下大小一的概率分别为 $1/2$ 和 $1/4$，差别就显出来了。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

取 $\Gamma(1/2)=\sqrt\pi$，得到 $\mathbb E e^{-sZ}=\exp(-\sqrt{\pi s})$。峰值不超过四的概率为 $\exp(-4^{-1/2})=e^{-1/2}$。两个独立副本之和的 Laplace 指数加倍，而 $4Z$ 将 $s$ 变成 $4s$ 后也让指数加倍；故和同分布于 $4Z$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

在 $M\le m$ 下，$(0,m]$ 里的泊松点分布不变。对各有限强度带求复合 Poisson 均值、方差并让下端趋零，得到均值 $\int_0^m x\,\nu(dx)=\alpha m^{1-\alpha}/(1-\alpha)$，方差 $\int_0^m x^2\nu(dx)=\alpha m^{2-\alpha}/(2-\alpha)$。它们都是有限的，因为已排除任意大的点；不作此排除时，$\int_1^\infty x\,\nu(dx)=\infty$，靠远端的大点使 $\mathbb EZ$ 发散。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

由命题 24.2，$\mathbb ER=2$，$\operatorname{Var}(R)=1/3+1=4/3$。若 $U=M^{-\alpha}=2$，则在相对高度表上条件点强度乘了二；$R-1$ 的均值是 $2\alpha/(1-\alpha)=2$，方差为 $2\alpha/(2-\alpha)=2/3$。故 $R$ 的条件均值为三，条件方差为 $2/3$。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

给定 $M=m$、$U=m^{-\alpha}$，除最高点外没有相对高度大于 $v$ 的点，其概率是 $\exp[-U\int_v^1\alpha z^{-\alpha-1}dz]=\exp[-U(v^{-\alpha}-1)]$。再用 $U$ 的率一指数密度积分得 $1/(1+v^{-\alpha}-1)=v^\alpha$。两高点的比值分布不是两次独立极大值比值的分布，因为它们来自同一张泊松点表。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

取 $h=y^{3/4}$。若两数中较小者至多 $h$ 而总和大于 $y$，则较大者必超过 $y-h$；若较小者也大于 $h$，事件概率由独立性等于 $h^{-2\alpha}=o(y^{-\alpha})$。所以最大值越过 $y$ 的概率下界与最大值越过 $y-h$ 的概率加这项的上界夹住总和的尾概率。两个最大值尾概率都同阶并渐近于 $2y^{-\alpha}$，比值结论成立。这里固定样本数为二，只观察很远的尾部；本章的联合极限则令样本数增长，在典型最大值尺度上看总量，另外几项大点不能忽略。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

$a_n=n^{2/3}$，积分 $b_n=(3/2)\int_{n^{-2/3}}^1 x^{-3/2}dx=3(n^{1/3}-1)$。原 Pareto 均值为三，全均值中心是 $n\cdot3/a_n=3n^{1/3}$，比 $b_n$ 大三。因此 $((S_n-3n)/a_n,M_n/a_n)\Rightarrow(L-3,M)$，不是加上三。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

$\Pr(M\le1/2)=e^{-2}$。在条件事件内，均值为 $\int_1^{1/2}x^{-1}dx=-\log2$，方差为 $\int_0^{1/2}1\,dx=1/2$。若把补偿上限也换成 $1/2$，小点和的条件均值恰被新补偿扣完，所得均值会变成零；这相当于偷偷移动了原来的条件分布。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

保留高于一的点、以及 $(\varepsilon,1]$ 的点减其平均。$L-L_\varepsilon$ 只剩 $\varepsilon$ 以下的中心化小点，均值零，方差 $(3/2)\int_0^\varepsilon x^{-1/2}dx=3\sqrt\varepsilon$。Chebyshev 给出越过 $0.1$ 的概率至多 $300\sqrt\varepsilon$，要求它不超过 $0.05$，只需 $\varepsilon\le(1/6000)^2=1/36{,}000{,}000$。这只是一个二阶矩保证，不是最小可用截断。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

当 $\alpha=1$ 时 $\nu(dx)=x^{-2}dx$。在 $\psi(at)$ 中令 $y=ax$，得到 $a\int_0^\infty(e^{ity}-1-ity{\bf1}_{y\le a})y^{-2}dy$。与 $a\psi(t)$ 相减留下 $-iat\int_1^a dy/y=-iat\log a$，公式对 $a<1$ 也按有向积分成立。$k$ 个副本之和的指数为 $k\psi(t)=\psi(kt)+itk\log k$，所以和同分布于 $kL+k\log k$。若把这个平移忘掉，在临界指数上便不能验证稳定关系。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

全均值中心变量为 $L-3$。给定 $M\le1$，它的条件均值为 $-3$，方差三。给定 $M\le4$ 时，$L$ 的条件均值为 $\tfrac32\int_1^4 x^{-3/2}dx=3/2$，故 $L-3$ 的均值为 $-3/2$，方差为 $3\sqrt4=6$。两个条件事件都有正概率，且条件矩有限而不同，已经排除了独立性；独立的话两个条件分布都要等于同一个边际分布。

</div>


## 第二十六章

[返回本章](26_brown_resnick_spectral_tilt_and_variogram.md)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

$n$ 个副本最大再除以 $n$ 的联合概率是 $\exp[-nV(nx)]$，负一次齐次性给 $nV(nx)=V(x)$，因而保持原律。单点中位数满足 $e^{-1/x}=1/2$，所以 $x=1/\log2$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

$g=\sigma^2 h$，极端系数为 $2\Phi(\sigma\sqrt h/2)$，尾依赖系数为 $2[1-\Phi(\sigma\sqrt h/2)]$。展开 $\Phi(z)=1/2+z/\sqrt{2\pi}+o(z)$，极端系数超过一的首项为 $\sigma\sqrt h/\sqrt{2\pi}$。以上使用的是未除二的增量方差。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

$W(t)-W(s)=(t-s)^\top G$，所以 $g=\|t-s\|^2$。当距离趋于无穷，$g\to\infty$，两个正态分布函数的参数均趋于正无穷，于是二元指数趋于 $1/x+1/y$，分布趋于两个单位 Fréchet 的乘积律。谱标记中共用少量高斯坐标，并不使不同地点的最终赢家必须来自同一个 Poisson 事件。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

以地点一为锚，另外两个相对差值方差都为一，而它们的协方差应为 $(1+1-9)/2=-7/2$。绝对值超过一，与 Cauchy–Schwarz 矛盾。也可用随机变量 $L^2$ 范数三角不等式：两段长度均一，第三段不可能长为三。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

若 $x<y$，$\log(y/x)>0$，第一项的高斯参数趋于正无穷，第二项趋于负无穷，指数极限 $1/x$。若 $x>y$，两项角色交换，得 $1/y$。总之为 $1/\min(x,y)$，与同一个单位 Fréchet 变量同时放在两地点的完全同步律相符。

</div>

## 第二十七章

[返回本章](27_extreme_anchor_and_conditional_spectral_process.md)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

锚点零时增量方差为一和四，均值 $(-1/2,-2)$；协方差对角元 $1,4$，非对角元 $(1+4-3)/2=1$。锚点一时增量方差是一和三，均值 $(-1/2,-3/2)$，两邻点相隔四，协方差 $(1+3-4)/2=0$，在联合高斯律下因此独立。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

$F=e^G$，其中 $G\sim N(-g/2,g)$。$\Pr(F\le1)=\Phi(\sqrt g/2)$，且 $\mathbb E(F;F>1)=\Phi(\sqrt g/2)$：乘 $e^G$ 会将高斯均值改为 $g/2$，归一常数恰为一。因此 $\mathbb E(F-1)_+=\Phi(\sqrt g/2)-\Phi(-\sqrt g/2)=2\Phi(\sqrt g/2)-1$。目标条件概率为 $\Phi(\sqrt g/2)\exp[-(2\Phi(\sqrt g/2)-1)/r]$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

极限邻点超过 $u$ 对应 $PF>1$。给定 $F$，其概率为 $\min(1,F)$，边界等号没有质量，因为 $P$ 独立且连续。沿用上题的倾斜，$\mathbb E\min(1,F)=\Pr(F\ge1)+\mathbb E(F;F<1)=2\Phi(-\sqrt g/2)$，等于 $2-2\Phi(\sqrt g/2)$。若 $g=0$，$F=1$ 恒定，直接得到一，也与连续极限一致。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

获胜事件在邻点的高度为 $rf$。独立的剩余谱点中，某一标记 $F'$ 会超过它当且仅当其高度在 $(rf/F',r)$ 中。因此总违例强度是 $r^{-1}\mathbb E_{\mathsf Q_s}(F'/f-1)_+$，所求概率是此数取负指数。即使 $r$ 相同，邻点谱比 $f$ 较小就会降低本场高度，并增大竞争强度；应由两者共同决定。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

两种条件律在联合阈值处之差为 $\mathsf Q_s(B\le1)(1-e^{-v/r})$，其中 $v=\mathbb E_{\mathsf Q_s}(B-1)_+$。它非负且不超过 $v/r$，而 $v\le \sum_j \mathbb E_{\mathsf Q_s}F(t_j)/z_j\le d/\varepsilon$。故统一差界为 $d/(r\varepsilon)$，固定邻点数和正的阈值下界时为 $O(1/r)$。

</div>


## 第二十八章

[返回本章](28_generalized_pareto_scores_and_information.md)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

给 $t\ge0$，由换元的单调性，$E>t$ 等价于 $Y>(\sigma/\xi)(e^{\xi t}-1)$，右门槛在原支持内。代生存函数，概率是 $(e^{\xi t})^{-1/\xi}=e^{-t}$。当 $Y\uparrow-\sigma/\xi$，$1+\xi Y/\sigma\downarrow0$，其对数趋负无穷，再除以负的 $\xi$ 就给 $E\to+\infty$。因此有有限端点的超越量仍映为无界指数变量。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

$\xi=0$ 时 $S_\sigma=(E-1)/\sigma$，$S_\xi=E^2/2-E$。率一指数有 $E_{\!P}E^k=k!$。故
$$
 E_{\!P}S_\xi^2=\tfrac14\cdot24-6+2=2,\qquad
 E_{\!P}S_\sigma S_\xi
     =\frac{(1/2)\cdot6-(3/2)\cdot2+1}{\sigma}
     =1/\sigma .
$$
并且二者的均值都为零，故正是信息矩阵在零形状时的对应项。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

若尺度已知，形状信息就是 $I_{\xi\xi}=2/[(1+\xi)(1+2\xi)]$；尺度未知时应扣去形状得分向尺度得分的投影方差 $I_{\sigma\xi}^2/I_{\sigma\sigma}$。剩
$$
 \frac{2}{(1+\xi)(1+2\xi)}
       -\frac1{(1+\xi)^2(1+2\xi)}
      =\frac1{(1+\xi)^2}.
$$
在给定的所有有限正则参数处，交叉项 $I_{\sigma\xi}$ 严格正，因此这两种信息严格不同。忽略未知尺度相当于省略了这笔投影损失。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

四个端点依次为 $5\sigma/2,\ 2\sigma,\ 5\sigma/3,\ \sigma$。在 $-2/5$ 时由（28.3）得尺度得分二阶矩 $5/\sigma^2$；在 $-1/2$、$-3/5$ 时，$e^{-2\xi E}$ 的期望发散且系数非零，所以该矩无限。最后 $\xi=-1$ 时是均匀密度，支持内部的导数恒 $-1/\sigma$，二阶矩 $1/\sigma^2$ 却有非零均值。更深的原因是移动尺度时端点外的一条长度正比于变化量的新区间含一阶概率质量，不能用内部平方根的二阶误差代替。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

对数尺度得分为 $S_\eta=\sigma S_\sigma$，所以它与 $S_\xi$ 的相关系数为
$$
 \frac{1/[(1+\xi)(1+2\xi)]}
    {\sqrt{[1/(1+2\xi)]\,[2/((1+\xi)(1+2\xi))]}}
     =\frac1{\sqrt{2(1+\xi)}} .
$$
它在 $\xi\downarrow-1/2$ 时趋于一。单独看两种得分的二阶矩都会发散，但形状得分扣除尺度方向后还剩有限的信息，正是例题里的 $1/(1+\xi)^2$。相关趋一不表示在边界本身仍有有限的二维得分矩阵。

</div>

## 第二十九章

[返回本章](29_finite_pareto_endpoint_hellinger_and_resolution.md)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

均匀密度仅在 $[0,b]$ 的交集贡献亲和度，所以 $\rho=\int_0^b[b\cdot b(1+\delta)]^{-1/2}\,dx=(1+\delta)^{-1/2}$。从而 $H^2=2[1-(1+\delta)^{-1/2}]\sim\delta$。定理中 $a=(\kappa-1)/2=0$，积分项恒零，$C_1=1$，精确相合。这也是只看一次观测是否出了旧支持即可取得正确量级的一个例子。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

用 $H^2\sim\tfrac12\delta_n^2\log(1/\delta_n)$。当 $\delta_n=n^{-1/2}$，$nH^2\sim\tfrac14\log n\to\infty$；当 $\delta_n=(n\log n)^{-1/2}$，$nH^2\to1/4$；当 $\delta_n=n^{-1/2}/\log n$ 时 $nH^2\sim1/(4\log n)\to0$。中间情形的乘积亲和度趋 $e^{-1/8}$，可从本文两式得到总变差的正下界 $1-e^{-1/8}$ 与上界 $\sqrt{2(1-e^{-1/8})}$，但并不确定一个精确的总变差极限数。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

在 $0<x<n^{1/\kappa}$ 时，每个读数不超过 $b(1-x/n^{1/\kappa})$ 的概率是 $1-x^\kappa/n$，独立相乘即给最大值公式。故缩放后的正差值极限生存函数为 $e^{-x^\kappa}$（$x\ge0$）；$\kappa=1$ 时即率一指数。$\kappa=3$ 时最大值的误差尺度是 $n^{-1/3}$，比两点区分的 $n^{-1/2}$ 慢。观察最大值当然能提供端点信息，却没有全部用到密度在旧支持内的变化。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

$X/b$ 的密度是 $\kappa(1-x)^{\kappa-1}$（$0<x<1$），由 Beta 积分均值 $1/(\kappa+1)$、方差 $\kappa/[(\kappa+1)^2(\kappa+2)]$。因此 $\widehat b$ 无偏且 $\operatorname{Var}(\widehat b)=b^2\kappa/[n(\kappa+2)]$。在 $\kappa>2$ 时，这比信息逆多
$$
 \frac{b^2}{n}\left[\frac{\kappa}{\kappa+2}-\frac{\kappa-2}{\kappa}\right]
    =\frac{4b^2}{n\kappa(\kappa+2)}>0 .
$$
样本均值可以在该区间达到正确的速率，但它没有达到对应的信息常数。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

将小端点 $b(1-\delta)$ 当作旧端点，原来的 $b$ 当作新端点；总距离对交换两律不变。比例移动是 $\delta'=b/[b(1-\delta)]-1=\delta/(1-\delta)>0$，且 $\delta'/\delta\to1$。因此 $\delta'^\kappa$、$\delta'^2$ 分别与 $\delta^\kappa$、$\delta^2$ 渐近相同，临界项还用 $\log(1/\delta')/\log(1/\delta)\to1$。三个首项连同系数均不变，只是原式中出现新增密度的那一薄段如今落在另一份分布的支持内。

</div>


## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

在二地点情形 $\theta(D)=1.3$，且 $\theta(\{i\})=1$。由（30.4）得到两个单点权重 $w_{\{1\}}=w_{\{2\}}=1.3-1=0.3$，再由总权重和为 $1.3$ 得 $w_{\{1,2\}}=0.7$。三个权重非负，且每个地点的相关权重和为一，故确为可实现的系数表。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

由（30.5），下端为 $\max(1.8,3(1.8)-3)=2.4$，上端为 $2(1.8)-1=2.6$。取 $\theta_{123}=2.6$，三个单点权重都为 $2.6-1.8=0.8$，三个双点权重都为 $2(1.8)-2.6-1=0$，三点权重为 $2.6+3-5.4=0.2$。每点所含权重之和为一。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

对每个非空 $A$，设 $g_A(S)=1_{\{A\cap S\ne\varnothing\}}$。若它不同时与 $S,T$ 相交，不等式 $g_A(S)+g_A(T)\ge g_A(S\cup T)+g_A(S\cap T)$ 取等号；若同时相交，左侧为二，右侧至多二。乘以非负权重求和即得次模性。如果 $S,T$ 不相交，$\theta(S\cap T)=0$，而 $g_A(S)+g_A(T)-g_A(S\cup T)$ 正好等于 $A$ 同时与两集合相交的指示函数，因此所问差值是覆盖两集合各至少一处的权重总量。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

（30.5）的下界至少为 $\theta_{23}=1.6$，上界不超过 $\theta_{12}+\theta_{13}-1=1.2$。下界高于上界，不存在可行的 $\theta_{123}$。这些双点值各自都位于 $[1,2]$，但不能由同一个三地点极值模型同时实现。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

全部权重总和等于 $\theta(D)=1$；对每个地点 $i$，包含它的权重和也等于单点系数一。二者之差 $\sum_{A:i\notin A}w_A=0$，由非负性，所有不包含 $i$ 的权重均为零。对所有 $i$ 应用该结论，唯一可能的非零权重即 $w_D=1$。同一门槛下，整体未超概率和任一地点未超概率相等，故某处未超但别处越界的事件概率为零。越界集合只有空集与全体集合两种具有正概率的模式。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

由独立性，两处都超越 $u$ 的概率为 $(1-e^{-1/u})^2=u^{-2}+O(u^{-3})$，因为单点越界概率为 $u^{-1}+O(u^{-2})$。乘以 $u$ 后趋零，故双点覆盖权重为零；这与独立模型只有两个单点权重各一的表示一致。有限门槛下两个独立地点仍有正概率共同越界。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

完全同步时所有地点共享同一个随机变量，所以只要至少一处越界，三处都越界，条件概率恰为一。独立模型下条件概率为 $(1-e^{-1/u})^3/(1-e^{-3/u})$，分子渐近 $u^{-3}$、分母渐近 $3/u$，因此条件概率渐近 $1/(3u^2)$ 并趋零。独立模型的全体集合权重为零，符合（31.3）。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

对 $u_n=n^{2/5}$，有 $u_n\to\infty$、$n/u_n=n^{3/5}\to\infty$、$n/u_n^3=n^{-1/5}\to0$，均成立。权重的一阶偏差是 $O(n^{-2/5})$，典型正态波动尺度为 $\sqrt{u_n/n}=n^{-3/10}$，偏差更小。对 $u_n=n^{9/10}$，三个条件也成立，因为 $n/u_n=n^{1/10}\to\infty$、$n/u_n^3=n^{-17/10}\to0$，但预期越界数增长明显慢，误差标准差仅按 $n^{-1/20}$ 下降。满足定理条件并不意味所有合法阈值的方差表现相同。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

单点系数都为一，联合地点系数为 $3/2$，所以（31.5）的两个边缘方差为 $u^2(e^{1/u}-1)=4(e^{1/2}-1)$。协方差为 $4(e^{(1+1-3/2)/2}-1)=4(e^{1/4}-1)$。两估计共享同一组向量观测，不应将其协方差设成零；若已知单位边际并直接在计算中固定单点系数为一，则这些单点参数本身不再估计，也不再有对应的抽样波动。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

合法权重为 $(1-c,1-c,c)$，故平方距离为 $(0.2-c)^2+(0.6-c)^2+(c-0.5)^2$。该严格凸二次函数的最小点是三个中心 $0.2,0.6,0.5$ 的平均值 $c=(0.2+0.6+0.5)/3=13/30$，位于合法区间 $[0,1]$ 内。于是最近可行权重为 $(17/30,17/30,13/30)$，两单点边际归一条件都恰好满足。

</div>


## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

$Q(u)=u$，所以 $b_r=\int_0^1u^{r+1}du=1/(r+2)$，前三依次为 $1/2,1/3,1/4$。$\ell_1=1/2$、$\ell_2=2/3-1/2=1/6$、$\ell_3=6/4-6/3+1/2=0$，故 $\tau_3=0$。虽然支持有界且对称，不必由此推断它属于 GEV 族。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

由定理 32.5 的 Gumbel 公式，$\ell_1=2\gamma$，$\ell_2=2\log2$，$\ell_3=2(2\log3-3\log2)$。比率为 $2\log3/\log2-3$（约 $0.170$），尺度二在比率中抵消。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

$\xi=1/2$ 时分位表达含 $V^{-1/2}$，一阶积分在零附近可积，但平方的 $V^{-1}$ 不可积，故均值存在、方差无限。用 $\Gamma(1/2)=\sqrt\pi$，
$$
 \ell_1=\mu+2\sigma(\sqrt\pi-1),\quad
 \ell_2=2\sigma\sqrt\pi(\sqrt2-1),\quad
 \tau_3=2\frac{\sqrt3-1}{\sqrt2-1}-3.
$$
这些 L 矩仍然有限，因为只需一阶绝对矩。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

Gumbel 的 $\tau_3(0)=2\log3/\log2-3>0$，因为 $3^2=9>2^3=8$。定理 32.6 证明该函数严格递增、左端极限 $-1$，所以零偏度对应唯一负形状。例题 32.8 给 $\tau_3(-1)=-1/3<0$，故根在 $(-1,0)$。每次取中点，若偏度为正则保留左半区，否则保留右半区；凭连续严格单调，二分区间长度趋零，唯一根被夹出。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

$\tau_3=-1/3$，由例题 32.8 及严格单调性，唯一形状为 $\xi=-1$。此时 $\ell_2=\sigma/2=3$ 得 $\sigma=6$，$\ell_1=\mu=8$，有限上端点 $\mu+\sigma=14$。第三项自动为 $-\sigma/6=-1$，恰与给定矩一致。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

$n=3$，$\hat b_0=(1+2+5)/3=8/3$、$\hat b_1=(0\cdot1+1\cdot2+2\cdot5)/6=2$、$\hat b_2=5/3$。故 $\hat\ell_1=8/3$、$\hat\ell_2=4-8/3=4/3$、$\hat\ell_3=10-12+8/3=2/3$，偏度为 $1/2$。成对核给 $(|2-1|+|5-1|+|5-2|)/6=4/3$；三样本核 $(5-2\cdot2+1)/3=2/3$，两者一致。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

例题 33.7 给 $\psi_0(x)=x-1/2$、$\psi_1(x)=x^2/2-1/6$。逐项积分：
$$
 \int_0^1(x-1/2)^2dx=1/12,\quad
 \int_0^1(x^2/2-1/6)^2dx=1/45,\quad
 \int_0^1(x-1/2)(x^2/2-1/6)dx=1/24.
$$
所以两维协方差矩阵为 $\begin{pmatrix}1/12&1/24\\1/24&1/45\end{pmatrix}$。这里是乘 $\sqrt n$ 后的极限协方差，原估计协方差近似需再除以 $n$。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

$\tau_3=0,\ell_2=1/6$。由例题 33.7，$\psi_2=(2+x^3)/3-3/4=x^3/3-1/12$，故 $\phi_3=6\psi_2-6\psi_1+\psi_0=2x^3-3x^2+x$。平方积分为
$$
 \int_0^1(2x^3-3x^2+x)^2\,dx
 =4/7-12/6+13/5-6/4+1/3=1/210.
$$
比率的一阶主项是 $\phi_3/\ell_2=6\phi_3$，故根号尺度渐近方差 $36/210=6/35$。此处只是 L 偏度推断，没有假定该均匀总体是 GEV。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

$\xi=3/4<1$，绝对一阶矩存在，所以定理 33.4 保证三个样本 L 矩及矩匹配参数一致。但 $2\xi=3/2>1$，由指数变量的小值幂积分看，$X$ 的二阶矩发散；定理 33.5 需要平方可积核，不能直接套用，也不能据一致性断言正常根号速度和高斯置信区间。需另研究重尾投影或别的估计规则。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

变换为 $y=2x+10$，排序不变。按照（33.1）或（33.2），$\hat b_r$ 变为 $2\hat b_r+10/(r+1)$。代入三个线性组合得到 $\hat\ell_1\mapsto2\hat\ell_1+10$、$\hat\ell_2\mapsto2\hat\ell_2$、$\hat\ell_3\mapsto2\hat\ell_3$，所以 $\hat\tau_3$ 不变。按唯一恢复公式，$\hat\xi$ 不变、$\hat\sigma$ 乘二、$\hat\mu$ 变为 $2\hat\mu+10$。这正是 GEV 分位函数作同一正仿射变换的参数关系。

</div>


## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

三个间距为 $E_j=j\log(X_{(n-j+1)}/X_{(n-j)})$（$j=1,2,3$）。由定理 34.1，它们独立同分布为均值 $\gamma$ 的指数变量。门槛的基准对数为 $\sum_{j=4}^n E_j/j$，由独立间距结构也独立于前三个间距。取指数并乘 $x_0$ 不改变此独立性。由（34.2），$H_3=(E_1+E_2+E_3)/3$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

由（34.3），$\operatorname{Var}(H_{10})=4/10=2/5$，$\operatorname{Var}(H_{40})=4/40=1/10$，协方差 $1/10$，相关系数 $\sqrt{10/40}=1/2$。差的方差为 $2/5+1/10-2(1/10)=3/10$。不能只将两方差直接相加。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

由（34.4），$H_1/H_5=5U$，其中 $U\sim\operatorname{Beta}(1,4)$，其生存函数为 $(1-u)^4$（$0\le u\le1$）。因此所求概率为 $\mathbb P(U>2/5)=(3/5)^4=81/625$。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

$(S_1/S_3,S_2/S_3)$ 与两个独立均匀变量的升序最小、最大值同分布。最小值大于 $1/4$ 且最大值小于 $3/4$ 恰是两个原变量都落入区间 $(1/4,3/4)$。故所求概率为 $(1/2)^2=1/4$。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

沿用 $S=E_1+E_2,U=E_1/S$。若 $U<1/2$，估计为 $SU$；否则为 $S/2$。$S,U$ 独立，$\mathbb E S=2\gamma$，$U$ 均匀。因此

$$
 \mathbb E H_{\rm selected}
 =2\gamma\left(\int_0^{1/2}u\,du+
                \int_{1/2}^1\tfrac12\,du\right)
 =2\gamma(1/8+1/4)=3\gamma/4.
$$

此次选择产生下偏，即使被选的每个候选在固定门槛时都无偏。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

单间距似然比为 $(1/2)e^E$。候选真速率为二时新间距密度 $2e^{-2e}$（$e>0$），且与前面的间距独立，故其条件期望为 $\int_0^\infty(1/2)e^e\,2e^{-2e}\,de=\int_0^\infty e^{-e}\,de=1$。即使比值可以很大，其条件平均仍恰为一。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

代入（35.1），$\Gamma(k+a)=\Gamma(3)=2$，$\Gamma(a)=1$，因此

$$
 M_2(1)=\frac{2e^3}{4^3}=\frac{e^3}{32}.
$$

它小于一，更小于当前阈值 $1/\alpha=10$，因此候选速率一仍属于 $C_2^\lambda$（对应候选尾指数一也仍属于 $C_2^\gamma$）。这里检查的是当前集合，而非之前所有集合的交集。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

由（35.2），导数为 $2-4/\lambda_0$，二阶导数为 $4/\lambda_0^2>0$，故最小点为 $\lambda_0=2$。这恰是指数样本的似然最大点，所以每个替代速率相对于它的似然比不超过一，混合也不超过一。由于 $\alpha<1$，阈值严格大于一，故该点必在当前置信集合内。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

两个速率集合的交集为 $(1,2)$，对应尾指数为 $(1/2,1)$。单独先取倒数则两尾指数集合为 $(1/2,2)$ 与 $(1/3,1)$，交集仍为 $(1/2,1)$。正数倒数映射是一一对应，故其像与集合交运算可交换。若两个集合由同一置信序列在同时好事件上构造，交集仍包含真值，因而保持原全路径覆盖保证；若它们仅是各自孤立的置信区间，就不能直接得到这一结论。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

可积鞅的固定线性组合仍为鞅，平均后非负且初值一。因此由定理 35.3，对它仍有全路径越界概率不超过 $\alpha$。若使用最大值，则其全路径越界事件是两个单独越界事件的并。由并集上界，其概率最多为 $\min(1,2\alpha)$，不能从两条单独上界直接得到 $\alpha$。若使用更严格阈值 $2/\alpha$，分别应用单个鞅的界后可以重新获得总错误概率不超过 $\alpha$。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

独立性给 $(2t)^{-2}(3t)^{-2}=t^{-4}/36$。乘 $t^2$ 后趋零，说明在单点的尾尺度看不到此共同越界；乘 $t^4$ 后等于 $1/36$，保留了内部尺度的联合质量。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

$\beta=3/2<2\alpha=2$，共同冲击支配联合尾。内部指数 $\gamma=3/2$，而较高阈值为 $3t$，故联合概率渐近于 $(3t)^{-3/2}=3^{-3/2}t^{-3/2}$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

前一情形的联合尾为 $t^{-\beta}$ 的首阶、边缘为 $t^{-\alpha}$，故条件概率渐近于 $t^{-(\beta-\alpha)}$；后一情形联合尾主阶为 $t^{-2\alpha}$，故条件概率渐近于 $t^{-\alpha}$。两个指数都正，所以两边的尾条件概率都趋零。仅判断零尾相关，无法区分它们的衰减速度。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

在临界线，两项相加。对角项为 $\max(1,2)^{-2}=1/4$，乘积项为 $1^{-1}2^{-1}=1/2$，所以所求极限是 $3/4$。中间项的指数 $\alpha+\beta=3$，乘 $t^2$ 后消失。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

边缘概率等于 $1-(1-t^{-\alpha})^2=2t^{-\alpha}-t^{-2\alpha}$。共同越界可由 $Z>t$ 直接引起，否则必须 $A,B>t$ 同时成立，所以联合尾为 $t^{-\alpha}+(1-t^{-\alpha})t^{-2\alpha}\sim t^{-\alpha}$。相除趋 $1/2$。这次公共项已经进入主尺度，因此不能套用定理 36.2 的轴上主极限。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

在此来源下 $R$ 分布函数为 $r^\alpha$。取 $\alpha=2$ 得 $\mathbb P(R\le1/2)=(1/2)^2=1/4$。密度为 $2r$，故 $\mathbb ER=\int_0^1 2r^2\,dr=2/3$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

临界线的两种来源极限各占一半。第一种比值趋于 1，不能进入 $R\le3/4$；第二种给 $(3/4)^\alpha$。因此条件概率极限为 $\tfrac12(3/4)^\alpha$，极限分布在 1 有 $1/2$ 的原子。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

代入（37.3）得 $t^{-2}-(4/3)t^{-3}+(1/2)t^{-4}$。由（37.2），共同越界质量为 $2t^{-2}-t^{-4}$。两者之比趋 $1/2$，所以虽然条件样本中总有不等读数，严格相等的公共冲击在临界线仍占极限的一半。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

$\gamma=\min(1.7,2)=1.7$，$\delta=2-1.7=0.3$。代 $t_n=n^{1/2}$，$nq(t_n)\sim n^{1-1.7/2}=n^{0.15}\to\infty$，且 $nt_n^{-\gamma-2\delta}=n^{1-(1.7+0.6)/2}=n^{-0.15}\to0$，所以两条要求都满足。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

$\widehat p=40/100=0.4$，故估计 $\widehat\gamma=-\log(0.4)/\log2\approx1.322$。由条件二项方差 $\widehat p(1-\widehat p)/100$ 和对数导数 $-1/(\widehat p\log2)$，标准误差约为 $\sqrt{(1-0.4)/(100\cdot0.4)}/\log2\approx0.177$。它只衡量抽样波动，两个阈值之间的尾部形状若仍离纯幂很远，不能由此误差条吸收近似偏差。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

用尾积分，$\mathbb E D_n=\int_0^n(1-x/n)^n\,dx=n/(n+1)$，趋于一，与速率一的指数极限均值一致。这是直接计算所得，不是单靠依分布收敛就推出的期望收敛。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

原最大项唯一时，每抽一次没命中它的概率 $2/3$，三次都不命中为 $(2/3)^3$，故零处质量为 $19/27$。若有两项并列最高，每次没命中最高分的概率为 $1/3$，故零处质量为 $1-(1/3)^3=26/27$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

阈值 $M_n-x/n=0.9-1/4=0.65$，在它及以上的是 $0.7,0.9$，所以 $K_n(x)=2$。四次都避开这两项的条件概率是 $(1-2/4)^4=1/16$。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

令 $p=x/(nt)$；给定最大项及其下标，其余 $n-1$ 项中落在 $[t-x/n,t]$ 的个数为二项变量。加上最大项本身，条件均值为 $1+(n-1)p$，条件方差为 $(n-1)p(1-p)$。典型最大项 $t$ 趋于一时，均值趋 $1+x$，方差趋 $x$；相应二项极限是加一的 Poisson($x$)，确实不集中成一个整数。样本增加和末段变窄在这里正好互相抵消。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

重抽命中原最大项的概率为 $1-(1-1/n)^{m_n}$，由于 $m_n/n\to1/2$，其极限是 $1-e^{-1/2}>0$。无论把缺口乘上怎样的严格正尺度，这一部分仍停在零，所以把原样本量减半仍无法修复连续极限。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

$a=1,\alpha=2$，目标是 $\sqrt n(1-M_n)$，极限在 $x\ge0$ 的生存函数为 $e^{-x^2}$。其 $1-\delta$ 分位点解 $e^{-x^2}=\delta$，为 $\sqrt{-\log\delta}$。重抽应用 $\sqrt m(M_n-M_m^*)$，当 $m=\lfloor\sqrt n\rfloor$ 时其缩放是 $n^{1/4}$ 量级，不是 $\sqrt n$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

充分大的 $m$ 使 $x/m<1$，此时 $K\sim{\rm Bin}(n,x/m)$。它的均值、方差依次是 $nx/m$ 和 $(nx/m)(1-x/m)$。对 $mK/n$ 二者为 $x$ 和 $x(m/n)(1-x/m)$。若 $m/n\to0$，后一个方差趋零，直接给依概率收敛到 $x$。若 $m/n\to\lambda>0$，二项均值趋 $x/\lambda$，二项极限是 Poisson($x/\lambda$)，故 $mK/n$ 趋向 $\lambda Z$ 的非退化分布，不能用集中到 $x$ 的论证。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

$M_1^*$ 条件于原样本只是在所有原始读数上等概率抽一项。经验分布依概率收敛到 $[0,1]$ 均匀律，而 $M_n\to1$，所以 $M_n-M_1^*$ 的条件分布也趋于 $[0,1]$ 上的均匀律。也可对固定 $x$ 用经验分布函数在 $M_n-x$ 处比较，并用均匀分布函数连续来处理中心移动。零处原子确实只有 $1/n$，但 $m=1$ 没有变大，自然不会产生最大值的指数极限。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

有放回概率为 $1-(1-1/n)^m$；不放回子集对每个下标有同样的进入概率，所有进入指标的和恒为 $m$，故命中原最大项的概率是 $m/n$。若比例趋于 $1/3$，两个极限分别为 $1-e^{-1/3}$ 与 $1/3$，都非零；若比例趋零才都消掉这个原子。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

两个尺度之比是 $\exp[(1/\widehat\alpha-1/\alpha)\log m]$。指数等于 $-(\widehat\alpha-\alpha)\log m/(\widehat\alpha\alpha)$，分子依概率趋零而分母依概率趋到 $\alpha^2>0$，所以比值趋一。如果还把该指数用于实际 $n$ 项端点上界，需要同样控制 $n^{1/\widehat\alpha}/n^{1/\alpha}$；相应的充分条件改为 $(\widehat\alpha-\alpha)\log n\to0$ 依概率。这也会控制重抽的尺度，因为充分大的 $n$ 有 $m\le n$。

</div>


## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

$6$ 初始的秩为 1；$3$ 在两数里最小，秩为 1；$8$ 在三数里最大，秩为 3；$4$ 在四数里为第二小，秩为 2。秩序列为 $(1,1,3,2)$。逐次插入编号给出 $[1]\to[2,1]\to[2,1,3]\to[2,4,1,3]$。只有第一与第三步的秩等于当时的样本数，故它们是纪录。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

用独立纪录指示，需要在第 2、3、4 步恰有一个成功；由 $G_4(z)=z(z+1)(z+2)(z+3)/24$ 可求。后三个因子的一次项系数为 $1\cdot2+1\cdot3+2\cdot3=11$，所以 $z^2$ 的系数、即所求概率为 $11/24$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

无新纪录的概率按插入秩是 $\prod_{t=2}^n(1-1/t)=1/n$；等价事件是全段最大值出现在第一位，其位置均匀。条条都是纪录的概率为 $\prod_{t=1}^n1/t=1/n!$；等价事件是每一条都严格大于前一条，即 $n!$ 种严格次序里唯一的正好递增次序。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

已知旧相对顺序等同于知道旧插入秩，并不改变后续独立秩。无纪录的条件概率为 $\prod_{t=n+1}^{n+m}(1-1/t)=n/(n+m)$；取补得 $m/(n+m)$。换成已知所有旧数值时，条件概率一般不同。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

$T_2>n$ 等价于 $N_n=1$，由最大值位置或 $G_n$ 的 $z$ 系数得 $1/n$。$T_3>3$ 等价于 $N_3\le2$，所以概率为 $1-1/3!=5/6$。生成函数的各次幂分别对应纪录数的概率，因此第一问读一项，第二问把 $z$ 和 $z^2$ 的系数相加。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

给定分位 $3/4$，每一步成功概率为 $1/4$。首次成功恰在第四步，要求先有三次失败，故概率为 $(3/4)^3(1/4)=27/256$。取值从 1 开始的几何等待的均值为 $1/(1/4)=4$，也可对条件尾 $(3/4)^m$ 从 $m=0$ 起求和。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

命题 41.1 的联合概率除以 $W_T=3$ 的条件概率，给出 $e^{-\log2}=1/2$，只要这个条件事件有正概率（这里阈值几乎必然严格正）。指数尺度的超额律不随阈值变，这是指数分布无记忆性的体现；原单位下的高度差通常没有这个性质。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

$R_2$ 的密度为 $u e^{-u}$，故由分部积分得 $\mathbb P(R_2>r)=\int_r^\infty u e^{-u}\,du=(1+r)e^{-r}$。期望 $\mathbb E e^{R_2/2}=\int_0^\infty u e^{-u/2}\,du=4$。指数增大到 $1$ 时，被积函数不再有衰减，变成 $u$，所以对应期望发散；两个结果没有冲突。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

$\mathbb P(W_n=m)=n/(n+m-1)-n/(n+m)=n/((n+m-1)(n+m))$。用 $\mathbb P(W_n\ge m)=n/(n+m-1)$ 作分母，得到危险率 $1/(n+m)$。这是把原来的最高读数积分掉，再按已经等到第 $m$ 步重新筛选后的概率；一旦知道旧读数，危险率始终是 $1-F(M_n)$，并不随已等待的步数下降。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

未知读数的基准尾是 $5/(5+m)$，解 $5/(5+m)\le1/4$ 得最小 $m=15$。若分位已知为 $0.95$，尾改成 $0.95^m$，所以最小整数为 $\lceil\log(1/4)/\log(0.95)\rceil=28$（除以负对数时不等号翻转）。因为已知的最高读数偏高，条件预测比粗略的条数基准需要更久才到同一概率水平。

</div>


## 第四十二章　同一个重尾尺度，能把本来不相关的高斯波动一起推大

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

将标准正态正半轴积分用 $u=z^2/2$ 换元，得
$$
m_\alpha=\frac{2^{\alpha/2-1}}{\sqrt\pi}\Gamma((\alpha+1)/2).
$$
形状 $\gamma/2$、尺度二的卡方密度在零点的主项为 $w^{\gamma/2-1}/[2^{\gamma/2}\Gamma(\gamma/2)]$，积分得累计概率 $\sim w^{\gamma/2}/[2^{\gamma/2}\Gamma(1+\gamma/2)]$。代 $w=\gamma/t^2$，极限为 $(\gamma/2)^{\gamma/2}/\Gamma(1+\gamma/2)$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

此时阈值是 $\sqrt2$、自由度为二。其密度容易积分为 $F_2(x)=\frac12+x/(2\sqrt{x^2+2})$，故 $\chi=2(1-F_2(\sqrt2))=1-1/\sqrt2$。若每路是真正独立的 Cauchy，则 $\Pr(X_2>t\mid X_1>t)=\Pr(X_2>t)\to0$。边缘同为 Cauchy 不说明它们共享同一个尺度。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

$(1-\rho)/(1+\rho)$ 对 $\rho\in(-1,1)$ 严格递减，自变量正且开根保持单调。$F_{\alpha+1}$ 严格递增，所以其上尾大小随 $\rho$ 严格增加。$\rho\downarrow-1$ 时自变量趋无穷，$\chi\to0$；$\rho\uparrow1$ 时趋零，由对称性 $F_{\alpha+1}(0)=1/2$，故 $\chi\to1$。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

在 $X_1>ut$ 条件事件中，$X_2/X_1=Z_2/Z_1$。用第 42.2 节的越界比例与倾斜方向分解，极限是
$$
u^{-\alpha}\left[1-F_{\alpha+1}\!\left(
(b-\rho)\sqrt{(\alpha+1)/(1-\rho^2)}\right)\right].
$$
要求 $X_2>ut$ 时，等价的比例门槛为 $ut/X_1$，依赖随机的越界幅度，并非固定 $b$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

换成向量 $(X_1,-X_2)$ 后，公共尺度不变，标准高斯方向相关变成 $-\rho$。所以所求是 $\chi(-\rho)=2[1-F_{\alpha+1}(\sqrt{(\alpha+1)(1+\rho)/(1-\rho)})]$。当 $\rho=0$ 时与上尾—上尾系数相同；这是方向对第二坐标反射对称的结果。

</div>

## 第四十三章　共同尺度的最大值极限：从极值 t 到近完全相关

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

$\mathbb E\max(W_1/(sy_1),W_2/(sy_2))=s^{-1}\mathbb E\max(W_1/y_1,W_2/y_2)$。若 $y_2\to\infty$，最大值点态趋于 $W_1/y_1$，并被两个可积项之和支配（取 $y_2$ 大于固定正数）。期望趋于 $1/y_1$，代入指数得到边缘 $\exp(-1/y_1)$；反过来亦同。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

若 $\rho=1$，有 $Z_2=Z_1$，谱权重相同，指数为 $\max(1/y_1,1/y_2)$。若 $\rho=-1$，有 $Z_2=-Z_1$，两个正部不会同时非零，点态最大值等于两项之和，指数为 $1/y_1+1/y_2$。按指数取负再指数化正好分解成边缘乘积：单次测量里的两路不会同时向上取极端，分别由不同观测产生的独立上极值在极限中得以保留。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

令 $A=(Z_1^+/x_1)^\alpha,\ B=(Z_2^+/x_2)^\alpha$。点态 $\max(A,B)\ge A,B$，且 $\max(A,B)\le A+B$，取期望再除以 $m_\alpha$ 即得。非退化高斯在两个交叉象限都给正概率，所以 $\mathbb E\max(A,B)$ 分别严格大于 $\mathbb EA,\mathbb EB$。第一象限上两项皆正，给 $\mathbb E\min(A,B)>0$，因此上界也严格。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

$C_n$ 为二项分布，试验次数 $n$，成功概率 $p_n$ 是单次至少一边越界。由 $np_n\to V_\alpha(x_1,x_2)$ 可用二项概率生成函数 $(1-p_n+p_n z)^n$ 得泊松极限。两路最大值同时在各自阈值以内等于 $C_n=0$，其极限就是泊松的零计数概率 $e^{-V_\alpha(x_1,x_2)}$。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

$\theta$ 的 Student 自变量平方为 $(\alpha+1)(1-\rho_\alpha)/(1+\rho_\alpha)$。第一种情形必须有 $\rho_\alpha\to1$，平方趋零，故 $\theta\to1$；第二种平方趋 $\tau/2$，故 $\theta\to2\Phi(\sqrt{\tau/2})$。第三种情形由 $1+\rho_\alpha\le2$ 得平方趋无穷，Student 族紧，$F_{\alpha+1}$ 的对应值趋一，故 $\theta\to2$。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

精确模型中总比值为 $2^\gamma$，故三个案例分别为 $\sqrt2,1,1/2$。前两者的 $U(t)$ 随 $t$ 增大无界，第三个趋向 $b-c/(-1)=b+c$，端点有限。因此“哪一段更长”读到的是尾指数而非分位的原始水平。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

$E[(n/k)V_{(rk)}]=nr/(n+1)\to r$，方差
$$
 \frac{n^2}{k^2}\frac{rk(n+1-rk)}{(n+1)^2(n+2)}
 \sim \frac r k.
$$
因为 $k\to\infty$，Chebyshev 紧跟均值收敛即得依概率极限。取 $r=1,2,4$ 同时控制只需对有限个失败事件取并集，并不需要这三个变量独立。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

指数型里原值比趋一，两间距都等于 $c\log2$，所以比也等于一。有限端点模型 $U(t)=L-c/t$ 中原值比仍趋一，但两间距分别为 $c/t$ 和 $2c/t$，比恰等于 $1/2$。原值比无法区分这两种尾形，间距比则不同。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

$c>0$ 保持秩，两个间距都乘 $c$ 且平移 $b$ 相消，因此比不变。取负会反转秩，原样本的低分位变成新样本高分位；新估计反映原分布的左尾，不再是原右尾指数的不变变换。原左右尾不必具有同一形状。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

$U(t)=L-c/t$、$U(t/2)=L-2c/t$，故 $L=2U(t)-U(t/2)$。相应估计为 $2X_{(n-k+1)}-X_{(n-2k+1)}$。两个尾分位各自趋于 $L$，可由尾秩比的一致性加 $U(t)\to L$ 得到；线性组合也趋于 $L$。系数二消除的是这个精确模型里 $t^{-1}$ 的偏差项；若指数是别的负数，比例不再是两倍。一致性本身也不表明这个外推一定改善一般模型下的速度或偏差。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

令总和 $T=\sum E_i$ 和比例 $P_i=E_i/T$，取前 $n$ 个比例作自由变量、末个为一减其和。Jacobian 为 $T^n$，联合密度为 $e^{-T}T^n$ 乘单纯形指示，因此积分掉总和得到单纯形上的常密度。均匀顺序统计量在 $0<v_1<\cdots<v_n<1$ 上的密度是常数 $n!$，相邻差加首尾间隔的线性换元行列式一，也给同一组常密度比例。将间距逐项累加便有 $\Gamma_j/\Gamma_{n+1}$ 表示。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

$U(t)=1-1/t$，所以 $\gamma=-1,A_\gamma=1$，方差 $(2+2^2)/(4(\log2)^2)=3/[2(\log2)^2]$。这时 $\theta=2$，三个独立增量系数为 $0,1,-1/2$；对应方差和为 $0+1+2(1/4)=3/2$，再除以 $(\log2)^2$ 正好一致。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

令 $\theta=2^{-\gamma}$，则间距波动分别是 $-W(1)+(\theta/2)W(2)$ 和 $-(\theta/2)W(2)+(\theta^2/4)W(4)$。由 $\operatorname{Cov}(W(r),W(s))=\min(r,s)$ 展开得
$$
 \frac{\theta}{2}-\frac{\theta^2}{4}
 -\frac{\theta^2}{2}+\frac{\theta^3}{4}
 =\frac{\theta(\theta-1)(\theta-2)}4 .
$$
因此一般非零，不能省略；$\gamma=0$ 时 $\theta=1$，此例巧合地为零，但不能从“相邻间距”本身推出零协方差。在这个高斯极限中的特殊零协方差也不自动给有限样本独立。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

两段的二阶偏移差是 $-1/10$ 与 $-3/10$，$A_\gamma=B_\gamma=\log2$，代入得中心 $\ell/[5(\log2)^2]$。$\ell=0$ 时这一阶偏差消失，极限恢复零中心；这不等于任意 $k$ 下的有限样本估计无偏。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

把 $A_\gamma$ 换成 $A_{\widehat\gamma_{\mathrm P}}$（零点按连续值计算），标准误为
$$
 \widehat{\mathrm{se}}
 =\frac{\sqrt{2+2^{-2\widehat\gamma_{\mathrm P}}}}
 {2\sqrt{k}\,A_{\widehat\gamma_{\mathrm P}}\log2}.
$$
一致性和连续性支持精确模型下的代入。若只有一阶尾条件，尾分位逼近速度可能慢于 $k^{-1/2}$；即使标准误的随机量级合理，你仍不能保证中心是原参数。需要能控制偏差的条件，或者另做偏差校正与门槛敏感性分析。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**解 46.1。** $a_n=10,\lambda_n=1$。严格阈值十给 $u=1$，故近似为 $e^{-1}$，绝对误差至多 $e^{-1}/2046$（约 $0.000180$）。事件 $\{M_n\le10\}$ 的严格阈值是十一，$u=1/2$，应近似为 $e^{-1/2}$。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**解 46.2。** 两个序列均有 $a_n=m$；前者相位为 $2$，后者为 $1$。取严格阈值一的概率减去阈值零的概率，得到第一种相位下零点质量收敛到 $e^{-2/3}-e^{-2}$（约 $0.3781$），第二种为 $e^{-1/3}-e^{-1}$（约 $0.3487$）。因此即使中心相同，该点的极限质量也不同。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**解 46.3。** 由两个相邻严格阈值相减，$\Pr(Z_\lambda=j)=e^{-\lambda q^{j+1}}-e^{-\lambda q^j}$。固定 $j$，$\lambda$ 越大则 $\Pr(Z_\lambda<j)$ 越小，故分布在通常随机序下增大。取 $\lambda=1/q$ 时，严格阈值 $j$ 的概率为 $e^{-q^{j-1}}$，等于 $Z_1<j-1$ 的概率。因此 $Z_{1/q}$ 与 $Z_1+1$ 同分布。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**解 46.4。** $k=8$ 时，用并合界有 $1-(1-2^{-8})^8\le 8\cdot2^{-8}=1/32<0.05$。$k=7$ 时，精确概率 $1-(1-2^{-7})^8$ 可用容斥前两项从下方估计，至少为 $8/128-\binom{8}{2}/128^2>0.05$。阈值再降低只会增加越界概率，故最小值是八。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**解 46.5。** 正尾和为 $\sum_{\ell\ge1}\Pr(Z_n\ge J+\ell)\le\sum_{\ell\ge1}q^{J+\ell-1}=q^J/(1-q)$。负尾和为 $\sum_{\ell\ge1}\Pr(Z_n<-(J+\ell-1))\le\sum_{\ell\ge1}e^{-q^{-J}q^{-(\ell-1)}}$；用 $q^{-(\ell-1)}\ge 1+(\ell-1)(q^{-1}-1)$ 后，它不超过题给的几何和。把 $Z_n$ 截到区间 $[-J,J]$，均值变化绝对值不超过这两项之和，而两项都随 $J$ 增大一致趋于零。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**解 47.1。** 安全状态只剩尾长零或一。从 $(1,0)$ 开始，四步状态概率依次为 $(1/2,1/2)$、$(1/2,1/4)$、$(3/8,1/4)$、$(5/16,3/16)$。终点概率和为 $1/2$。首个候选起点的概率为 $1/4$，后两个候选起点各为 $1/8$，总和为 $1/2$。三个普通窗口各以 $1/4$ 的概率全为正面，期望为 $3/4$。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**解 47.2。** 合法的无序下标对必须至少相隔三：$(1,4),(1,5),(1,6),(2,5),(2,6),(3,6)$。前三组的联合概率为 $(1/4)(1/8)=1/32$，后三组为 $(1/8)^2=1/64$。有序对每组计两次，故 $\mathbb E[N(N-1)]=2(3/32+3/64)=9/32$。均值为 $1/4+5/8=7/8$，所以均值平方为 $49/64$，远高于真实阶乘矩。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**解 47.3。** $n_m(1-p)=(3/2)2^m$，因此 $a_{n_m}=m$ 且 $\lambda_{n_m}=3/2$。阈值 $m+1$ 对应 $j=1$，给出 $e^{-3/4}$。若错误地用普通窗口总数当作 Poisson 起点数，则其均值 $(n_m-m)2^{-(m+1)}$ 趋于 $3/2$，零概率会被估成 $e^{-3/2}$。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**解 47.4。** 把分母乘回去并比较 $z^n$ 系数，得 $U_0=\cdots=U_{k-1}=1$，$U_k=1-p^k$，并对 $n\ge k+1$ 有 $U_n=U_{n-1}-(1-p)p^k U_{n-k-1}$。$k=3,p=1/2$ 时，$U_3=7/8$，$U_4=7/8-1/16=13/16$，$U_5=13/16-1/16=3/4$。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**解 47.5。** 对上尾取阈值 $k=a_n+J+1$。有起点才会越界，故并合界给 $\Pr(R_n-a_n>J)\le\mu_n=\lambda_n p^{J+1}+o(1)\le p^J+o(1)$。对下尾取严格阈值 $a_n-J$，用定理 47.2 得 $\Pr(R_n-a_n<-J)=e^{-\lambda_n p^{-J}}+o(1)\le e^{-p^{-J}}+o(1)$。先选固定 $J$ 使这两个主界之和小于 $\delta/2$，再令 $n$ 充分大控制两个误差即可。

</div>
