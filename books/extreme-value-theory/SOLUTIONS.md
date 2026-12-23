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
