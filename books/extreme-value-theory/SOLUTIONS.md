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
