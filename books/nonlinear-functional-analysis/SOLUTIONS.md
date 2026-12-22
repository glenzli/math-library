# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 对 $x\in B$，由 Cauchy–Schwarz 不等式，
$$
|\langle x-a,u\rangle|\le\|x-a\|\|u\|\le R.
$$
所以 $\phi$ 的输入在其定义域内，且 $\|T(x)-a\|=|\phi(\langle x-a,u\rangle)|\le R$。内积坐标 $x\mapsto\langle x-a,u\rangle$ 连续，再与 $\phi$ 及 $s\mapsto a+su$ 复合，得到 $T$ 连续。

$T(B)$ 包含在线段 $L=\{a+tu:t\in[-R,R]\}$ 中。$L$ 是紧区间 $[-R,R]$ 的连续像，故紧，并且在 $H$ 中闭。因此 $\overline{T(B)}$ 是 $L$ 的闭子集，因而紧。定理 1.7 的条件全部满足。

若 $x=T(x)$，则 $x\in L$，可写成 $x=a+tu$，其中 $|t|\le R$。由于 $\langle x-a,u\rangle=t$，不动点方程化为 $\phi(t)=t$。反过来，若 $t\in[-R,R]$ 满足 $\phi(t)=t$，代入可知 $a+tu$ 是不动点。当 $\phi(t)=t$ 时，每个 $t\in[-R,R]$ 都满足方程，所以不动点集恰为 $L$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 由引理 1.4，对 $x\in B$，
$$
\|\Pi_E(x)-a\|=\|P_E(x-a)\|\le\|x-a\|\le R.
$$
故 $\Pi_E(B)\subset B$。又因为 $0\in E$，引理 1.4 的最小距离公式给出
$$
\|x-\Pi_E(x)\|=\|(x-a)-P_E(x-a)\|\le\|x-a\|\le R.
$$
若 $R=0$，上确界为零。若 $R>0$，由于 $H$ 无限维而 $E$ 有限维，可取 $w\in H\setminus E$。令 $z=w-P_Ew$，则 $z\ne 0$，且由引理 1.4，$z\perp E$。取 $x=a+Rz/\|z\|$，则 $x\in B$，且 $P_E(x-a)=0$。这时 $\Pi_E(x)=a$，误差恰为 $R$。综上，所求上确界为 $R$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 由例 1.2 的范数计算和引理 1.4 的投影估计，$P_mS$ 的值在 $B\cap E_m$ 内。若 $x=P_mS(x)$，比较第 $2$ 至第 $m$ 个坐标可知前 $m$ 个坐标都等于 $t=x_1$；$m=1$ 时只有一个坐标，也可这样写。其余坐标为零，故 $\|x\|^2=mt^2$。比较首坐标得
$$
t=\sqrt{1-mt^2}.
$$
因此 $t\ge 0$ 且 $(m+1)t^2=1$。取 $t=1/\sqrt{m+1}$ 时，右端也等于 $t$，且 $\|x\|^2=m/(m+1)\le 1$。所以唯一不动点为
$$
x^{(m)}=\frac{1}{\sqrt{m+1}}\sum_{j=1}^m e_j.
$$
不作投影时，$S(x^{(m)})$ 比 $x^{(m)}$ 多出第 $m+1$ 个坐标 $1/\sqrt{m+1}$，故
$$
\|x^{(m)}-S(x^{(m)})\|=\frac1{\sqrt{m+1}}.
$$

对每个固定的坐标 $j$，$x^{(m)}$ 的第 $j$ 个坐标趋于零。若有范数收敛子列，由坐标估计 $|z_j|\le\|z\|$，它的极限在每个坐标上都为零，只能是零向量。但 $\|x^{(m)}\|^2=m/(m+1)\to 1$，与范数的连续性矛盾。

这里确实得到了误差趋于零的近似解，却不能从对应的像点 $S(x^{(m)})$ 中抽出范数收敛子列；否则，由误差趋于零，同一组下标下的 $x^{(m)}$ 也会收敛。这正是定理 1.7 的证明最后需要像相对紧的地方。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 先设 $A$ 相对紧。给定 $\varepsilon>0$，由定义 1.3 和紧集的有限子覆盖性质，可用有限个半径为 $\varepsilon/3$ 的开球覆盖 $K=\overline A$，记球心为 $p_1,\ldots,p_s\in K$。每个 $p_i$ 的坐标平方可和，所以 $\|p_i-P_mp_i\|\to 0$。球心只有有限个，故当 $m$ 足够大时，对所有 $i$ 都有 $\|p_i-P_mp_i\|<\varepsilon/3$。

给定 $z\in A$，选取满足 $\|z-p_i\|<\varepsilon/3$ 的球心。由于取坐标尾部不会增大范数，
$$
\|z-P_mz\|
\le\|(z-p_i)-P_m(z-p_i)\|+\|p_i-P_mp_i\|
<2\varepsilon/3.
$$
取上确界后仍至多为 $2\varepsilon/3$，所求极限为零。

反过来，设该极限为零。给定 $\varepsilon>0$，取 $m$ 使 $\sup_{z\in A}\|z-P_mz\|<\varepsilon/2$。由引理 1.4，$P_m(A)$ 有界。它在 $E_m$ 中的闭包是有限维闭有界集，因而紧。用有限个半径为 $\varepsilon/2$ 的球覆盖这个闭包。若 $P_mz$ 离其中一个球心 $c$ 不到 $\varepsilon/2$，则
$$
\|z-c\|\le\|z-P_mz\|+\|P_mz-c\|<\varepsilon.
$$
于是 $A$ 可被有限个半径为 $\varepsilon$ 的 $\ell^2$ 开球覆盖。由于 $\varepsilon$ 任意，且 $\ell^2$ 完备，由例 1.8 中使用的全有界性判据，$\overline A$ 紧。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 给定 $\varepsilon>0$，由一致收敛可选一个 $N$，使
$$
\sup_{x\in B}\|T_N(x)-T(x)\|<\varepsilon/2.
$$
由定义 1.3，$\overline{T_N(B)}$ 紧，故可用有限个半径为 $\varepsilon/2$ 的开球覆盖。对任意 $x\in B$，取覆盖 $T_N(x)$ 的一个球的球心 $c$，则
$$
\|T(x)-c\|\le\|T(x)-T_N(x)\|+\|T_N(x)-c\|<\varepsilon.
$$
同一组球心、半径改为 $\varepsilon$，就覆盖了 $T(B)$。Hilbert 空间完备，由例 1.8 中使用的全有界性判据，$\overline{T(B)}$ 紧。

由定理 1.7，每个 $T_n$ 都有不动点。任意选取 $x_n$ 使 $T_n(x_n)=x_n$，则
$$
\|x_n-T(x_n)\|
=\|T_n(x_n)-T(x_n)\|
\le\sup_{x\in B}\|T_n(x)-T(x)\|\longrightarrow 0.
$$
从紧集 $\overline{T(B)}$ 中抽取一个收敛子列 $T(x_{n_k})\to y$。由上述误差估计，$x_{n_k}\to y$，这给出了所需的收敛子列。

若 $(x_{n_k})$ 是任一范数收敛子列，记其极限为 $y$，则由 $B$ 的闭性，$y\in B$。误差估计给出 $T(x_{n_k})\to y$，而 $T$ 的连续性给出 $T(x_{n_k})\to T(y)$。故 $T(y)=y$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 对 $x\in[0,1]$，$T(x)\in[1/3,1/2]\subset[0,1]$，并且对任意 $x,y\in[0,1]$，
$$
|T(x)-T(y)|=\frac{|x-y|}{(2+x)(2+y)}\le\frac14|x-y|.
$$
闭区间在通常距离下完备，故由定理 2.2 存在唯一不动点 $p$。逐次代入得到
$$
x_1=\frac12,\qquad x_2=\frac25,\qquad x_3=\frac5{12}.
$$
由式 (2.1)，$|x_3-p|\le (1/4)^3(1/2)/(1-1/4)=1/96$。由式 (2.3) 的第二条，
$$
|x_3-p|\le\frac{1/4}{1-1/4}\left|\frac5{12}-\frac25\right|=\frac1{180}.
$$
因为 $1/180<1/100<1/96$，使用 $q=1/4$ 得到的这两个界中，只有后验界能保证达到所要求的精度。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** $T$ 把 $\mathbb R$ 送回自身，并且将每对点的距离乘以 $q$。解 $p=qp+1-q$ 得 $p=1$。递推式可写成 $x_{n+1}-1=q(x_n-1)$，由 $x_0=0$ 得 $x_n=1-q^n$。于是 $|x_n-p|=q^n$，而
$$
|x_{n+1}-x_n|=(1-q)q^n,\qquad n\ge0.
$$
除以 $1-q$ 就得到式 (2.3) 的第一条等号。对 $n\ge1$，用 $|x_n-x_{n-1}|=(1-q)q^{n-1}$ 乘以 $q/(1-q)$，得到第二条等号。

令 $s=1+\delta/(1-q)$。它满足 $s=qs+1-q+\delta$，所以 $y_{n+1}-s=q(y_n-s)$，从而 $y_n=s(1-q^n)\to s$。本题每步的误差恰为 $|y_{n+1}-Ty_n|=\delta$，式 (2.5) 取 $\eta=\delta$，其右端趋于 $\delta/(1-q)$。实际误差 $|y_n-p|$ 也趋于 $|s-p|=\delta/(1-q)$，因此长期上界达到。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** $T(x)\ge x\ge0$，所以 $T$ 是自映射。对 $x>y\ge0$，
$$
T(x)-T(y)=(x-y)\left(1-\frac1{(1+x)(1+y)}\right).
$$
括号中的数严格介于 $0$ 和 $1$ 之间，这证明了距离严格缩小。但令 $x=y+1$、$y\to\infty$，这个距离比趋于 $1$，故不可能有统一的 $q<1$。又因为 $T(x)>x$ 对每个 $x\ge0$ 成立，$T$ 没有不动点。

迭代满足 $x_{n+1}-x_n=1/(1+x_n)>0$。如果递增列 $(x_n)$ 有上界 $M$，则每一步至少增加 $1/(1+M)$，从而 $x_n\ge x_0+n/(1+M)$，矛盾。因此 $(x_n)$ 递增而无上界，趋于 $+\infty$；代回步长公式便得 $|x_{n+1}-x_n|\to0$。本题的空间本身是完备的，缺少的是统一的压缩比例，而不是接纳极限的条件。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 给定 $\varepsilon>0$。因为 $\eta_j\to0$ 且 $1-q>0$，可取 $N$ 使得对所有 $j\ge N$，都有 $\eta_j\le(1-q)\varepsilon/2$。把 $y_N$ 当作新的起点，考察点列 $(y_{N+k})_{k\ge0}$。这些点都在 $X$ 中，其逐步误差不超过 $(1-q)\varepsilon/2$。由命题 2.7 的式 (2.5)，
$$
d(y_{N+k},p)\le q^k d(y_N,p)+(1-q^k)\frac{\varepsilon}{2}.
$$
第二项至多为 $\varepsilon/2$，而第一项在 $k$ 充分大时小于 $\varepsilon/2$，包括 $q=0$ 的情形。因此 $y_n$ 最终一直满足 $d(y_n,p)<\varepsilon$。早期误差已经包含在 $d(y_N,p)$ 中，不需要把所有误差直接加起来。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 记 $F=T^2$。它是非空完备度量空间 $X$ 上的压缩自映射，由定理 2.2 有唯一不动点 $p$。由复合的结合律，
$$
F(Tp)=T(Fp)=Tp,
$$
故 $Tp$ 也是 $F$ 的不动点，只能等于 $p$。反过来，$T$ 的每个不动点都是 $F$ 的不动点，所以 $p$ 也是 $T$ 的唯一不动点。对任意 $x_0\in X$，偶数步 $x_{2n}=F^n(x_0)$ 与奇数步 $x_{2n+1}=F^n(Tx_0)$ 分别是从两个起点出发的 $F$ 迭代。定理 2.2 保证两列都趋于 $p$，所以整列趋于 $p$。这里没有用 $T$ 保持极限。

对给定的算式，在 $[0,1]$ 上有 $0\le T(x)\le1/2$；而对 $z\in[0,1/2]$ 有 $2z-3/2\le-1/2$，故 $T(z)=z/4$。所以 $T^2(x)=T(x)/4$。取两个实数的最大值时，若两个输入各自改变至多 $M$，最大值也改变至多 $M$：新最大值不超过旧最大值加 $M$，交换新旧再得另一方向。应用于 $x/4$ 和 $2x-3/2$，得到 $|T(x)-T(y)|\le2|x-y|$。因此 $T^2$ 的压缩常数可取 $1/2$，且 $[0,1]$ 在通常距离下完备。另一方面，$T(7/8)=1/4$，$T(1)=1/2$，输出的距离 $1/4$ 大于输入的距离 $1/8$，所以 $T$ 本身不是压缩映射。由于 $T(0)=0$，所有逐步迭代都收敛到 $0$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 对任意 $x\in[-1,1]$ 和 $|p|\le 1/4$，有
$$
|T_p(x)|\le \frac14+\frac14\cdot\frac32=\frac58<1,
$$
所以 $T_p$ 是 $X$ 的自映射。状态导数满足
$$
\left|\frac14\cos x+\frac p2\right|\le \frac14+\frac18=\frac38.
$$
由中值定理可取公共收缩常数 $q=3/8$。另一方面，
$$
|T_p(x)-T_r(x)|=|p-r|\left|1+\frac x2\right|
\le \frac32|p-r|,
$$
所以可取 $L=3/2$。闭区间 $X$ 非空且完备，命题 3.2 给出唯一不动点，以及
$$
|\xi(p)-\xi(r)|\le \frac{3/2}{1-3/8}|p-r|=\frac{12}{5}|p-r|.
$$
由于 $T_0(0)=0$，唯一性给出 $\xi(0)=0$。此时在式 (3.1) 的分子中只需比较两条规则在 $0$ 处的值。由 $|T_p(0)-T_0(0)|=|p|$，得到
$$
|\xi(p)-\xi(0)|\le \frac85|p|,
$$
在 $p\ne 0$ 时严格小于前一界。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 写 $z=(x,y)$、$w=(a,b)$。由 $|\sin x-\sin a|\le |x-a|$，
$$
\|T(p,z)-T(p,w)\|^2
\le \frac14|y-b|^2+\frac1{16}|x-a|^2
\le \frac14\|z-w\|^2.
$$
可取公共收缩常数 $q=1/2$。又因 $T(p,0)=(p,0)$，对 $z\in X$ 有
$$
\|T(p,z)\|\le \tfrac12\|z\|+|p|<\tfrac34,
$$
故自映射条件成立。参数区间是开集，状态空间是正半径闭球，而公式在全部参数与状态空间上为 $C^1$，所以可以使用定理 3.4。

在 $p=0$ 处，原点是唯一不动点。在 $(p,z)=(0,0)$ 计算得到
$$
A=\begin{pmatrix}0&1/2\\1/4&0\end{pmatrix},
\qquad B=\begin{pmatrix}1\\0\end{pmatrix},
\qquad A^2=\tfrac18 I.
$$
式 (3.3) 中的级数绝对收敛，可以把相邻的偶次项和奇次项配对：
$$
\xi'(0)=\sum_{j=0}^\infty A^jB
=\sum_{k=0}^\infty (1/8)^k(B+AB)
=\frac87\begin{pmatrix}1\\1/4\end{pmatrix}
=\begin{pmatrix}8/7\\2/7\end{pmatrix}.
$$

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 对 $x\in X$，$|T_p(x)|\le |p|+q<1$。又有
$$
|T_p(x)-T_p(y)|=q\bigl||x|-|y|\bigr|\le q|x-y|,
$$
故全族有公共收缩常数 $q$。闭区间 $X$ 非空且完备，参数方向上的输出差为 $|p-r|$，所以命题 3.2 给出唯一且随参数 Lipschitz 变化的不动点。

不动点方程等价于 $p=x-q|x|$。当 $x\ge 0$，右侧为 $(1-q)x$；当 $x<0$，右侧为 $(1+q)x$。所以 $x$ 与 $p$ 同号，且
$$
\xi(p)=
\begin{cases}
p/(1-q),&p\ge 0,\\
p/(1+q),&p<0.
\end{cases}
$$
这两个分支的值都在 $X$ 内。由于 $\xi(0)=0$，右差商的极限为 $1/(1-q)$，左差商的极限为 $1/(1+q)$。两者因 $q>0$ 而不同，故 $\xi$ 在 $0$ 处不可导。虽然参数方向的依赖是仿射的，$T$ 在 $x=0$ 处没有状态导数，因而不满足定理 3.4 的联合 $C^1$ 条件。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 由于 $\alpha\ge 1$ 且 $0<p<1$，有 $0<p^\alpha\le p$。因此对 $x\in[0,1]$，
$$
0\le T_p(x)\le 1-p+p^\alpha\le 1.
$$
固定 $p$ 时，输出差为 $(1-p)|x-y|$，所以每条规则都严格收缩，最小收缩常数是 $1-p$。固定 $x$ 时，
$$
\frac{d}{dp}T_p(x)=-x+\alpha p^{\alpha-1}\in[-1,\alpha].
$$
由中值定理，对任意 $p,r\in(0,1)$ 和 $x\in X$，有 $|T_p(x)-T_r(x)|\le\alpha|p-r|$。

不动点方程是 $px=p^\alpha$，因而 $\xi(p)=p^{\alpha-1}\in X$，且解唯一。当 $\alpha=1$ 时它是常值。若 $\alpha\ge 2$，则 $\xi'(p)=(\alpha-1)p^{\alpha-2}$ 的绝对值至多为 $\alpha-1$，由中值定理，$\xi$ 在整个 $(0,1)$ 上是 Lipschitz 的。若 $1<\alpha<2$，对 $0<p<1/2$ 比较 $p$ 和 $2p$，得到
$$
\frac{|\xi(2p)-\xi(p)|}{|2p-p|}
=(2^{\alpha-1}-1)p^{\alpha-2}\longrightarrow +\infty
\qquad(p\downarrow 0).
$$
故所求范围是 $\alpha=1$ 或 $\alpha\ge 2$。这一族始终没有公共收缩常数，但只有在中间这段指数范围内，不动点才失去全区间的 Lipschitz 界。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 固定 $p_0\in U$。定理 3.4 证明中估计状态导数的那一步，只用了固定参数下的收缩不等式：先在球内取差商，再用连续性把界传到球面。因此
$$
\|D_xT(p_0,x)\|\le q_{p_0}\qquad(x\in X).
$$
取以 $p_0$ 为球心、正半径的闭球 $K\subset U$。$K\times X$ 是有限维欧氏空间中的闭有界集，故为紧集。连续的矩阵值函数 $D_xT$ 在其上一致连续。因此可取 $\delta>0$，使开球 $B(p_0,\delta)\subset K$，且对每个 $p\in B(p_0,\delta)$ 和每个 $x\in X$，
$$
\|D_xT(p,x)-D_xT(p_0,x)\|\le \frac{1-q_{p_0}}2.
$$
于是对这些 $p,x$，都有 $\|D_xT(p,x)\|\le q_*=(1+q_{p_0})/2<1$。

任取 $x,y\in X$，连接它们的线段仍在闭球 $X$ 内。对 $t\mapsto T(p,y+t(x-y))$ 逐分量使用微积分基本定理，得到
$$
T(p,x)-T(p,y)=\int_0^1 D_xT(p,y+t(x-y))(x-y)\,dt.
$$
取范数即得 $\|T(p,x)-T(p,y)\|\le q_*\|x-y\|$。因此在开参数邻域 $B(p_0,\delta)$ 内，自映射条件和公共收缩条件都成立，可以应用定理 3.4。各邻域中得到的是同一个不动点映射，因为对每个参数，$X$ 上的不动点唯一。由于 $p_0$ 任意，$\xi$ 在整个 $U$ 上为 $C^1$，且每一点都满足式 (3.3) 的导数公式；范数估计中的公共常数可以在该点的邻域内选取，不必全域通用。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 由命题 4.2，三个加权绝对行和依次为
$$
\frac{(1/4)3+3/4}{3}=\frac12,\qquad
\frac{3}{10}+\frac25=\frac7{10},\qquad
\frac13+\frac16=\frac12.
$$
所以 $\|A\|_w=7/10$。按第二行的符号取 $z=(3,1,-1)^\mathsf{T}$。此时 $\|z\|_w=1$，而 $Az=(0,7/10,-1/2)^\mathsf{T}$，故 $\|Az\|_w=7/10$，达到算子范数。

因为 $|A|w\le(7/10)w$，命题 4.3 保证存在唯一不动点 $p$，且迭代收敛于它。这里 $x^{(1)}-x^{(0)}=b$，$\|b\|_w=\max\{1/3,0,1\}=1$。由式（4.2），对每个 $k\ge0$，
$$
\|x^{(k)}-p\|_w\le \frac{10}{3}\left(\frac7{10}\right)^k.
$$

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 由命题 4.2，
$$
\|A\|_w=\frac1{10}+\max\left\{\frac9{5r},\frac r5\right\}.
$$
两个候选值都必须小于 $9/10$。第一个条件给出 $r>2$，第二个给出 $r<9/2$，所以所求范围是 $2<r<9/2$。

两个正数 $\frac9{5r}$ 和 $\frac r5$ 的乘积恒为 $9/25$，故较大者至少是 $3/5$。仅当两者相等时达到这个下界，即 $r=3$。因此最小范数是 $1/10+3/5=7/10$，由 $r=3$ 唯一达到。另一方面，
$$
\det(\lambda I-A)=\left(\lambda-\frac1{10}\right)^2-\frac9{25},
$$
所以特征值为 $7/10$ 和 $-1/2$，谱半径也为 $7/10$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 因为 $B$ 是上三角矩阵，特征值是对角元 $1/2,1/4,1/3$，所以 $\rho(B)=1/2<1$。由引理 4.6，级数给出的 $w$ 是 $(I-B)w=\mathbf{1}$ 的唯一解。把方程按从末行到首行的顺序写出：
$$
\frac23 w_3=1,\qquad
\frac34 w_2-\frac32w_3=1,\qquad
\frac12 w_1-w_2=1.
$$
依次得到 $w_3=3/2$、$w_2=13/3$、$w_1=32/3$。由于 $Bw=w-\mathbf{1}$，由命题 4.2，
$$
\|B\|_w=\max_i\left(1-\frac1{w_i}\right)
       =1-\frac3{32}=\frac{29}{32}.
$$

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 令 $B=|A|$。对每组正权 $w$，命题 4.2 与式（4.3）给出
$$
\|A\|_w=\|B\|_w\ge \rho(B).
$$
现在任取 $r>\rho(B)$。由于 $r>0$，有 $|A/r|=B/r$，且矩阵除以 $r$ 就把每个特征值除以 $r$，所以 $\rho(|A/r|)=\rho(B)/r<1$。命题 4.8 给出一组正权使 $\|A/r\|_w<1$，即 $\|A\|_w<r$。这样的 $r$ 可以任意逼近 $\rho(B)$，所以下确界恰为 $\rho(B)$。

取练习 4.3 的矩阵 $B$。它逐项非负，谱半径是 $1/2$。对任意正权 $w$，第一行的加权行和是
$$
\frac12+\frac{w_2}{w_1}>\frac12.
$$
因此 $\|B\|_w$ 总是严格大于下确界 $1/2$，没有正权达到它。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 令 $u=(2,1)^\mathsf{T}$。直接相乘得到 $|A|u=(5/4)u$，所以 $\rho(|A|)\ge5/4>1$。由命题 4.8，不存在使 $T$ 收缩的正权无穷范数。

实际矩阵满足 $A^2=-(5/16)I$：对角元是 $1/4-9/16=-5/16$，非对角元相消。因此
$$
T^2(x)=-\frac5{16}x+(I+A)b.
$$
由命题 4.2，它在普通无穷范数下的精确收缩常数为 $5/16$。又因为 $(I-A)(I+A)=(I+A)(I-A)=(21/16)I$，方程 $(I-A)p=b$ 有唯一解
$$
p=\frac{16}{21}(I+A)b.
$$
由 $T(p)=p$，每步误差乘以 $A$。对任意初值及每个 $m\ge0$，
$$
\begin{aligned}
x^{(2m)}-p&=\left(-\frac5{16}\right)^m(x^{(0)}-p),\\
x^{(2m+1)}-p&=\left(-\frac5{16}\right)^m A(x^{(0)}-p).
\end{aligned}
$$
两式的右端都趋于零，所以奇数步和偶数步都趋于 $p$，整条迭代也趋于 $p$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 由 $(-v,u)=(u,v)$ 得 $-v=u=v$，所以唯一的不动点是 $(0,0)$。又有 $T^2x=-x$ 和 $T^4x=x$。若 $x_0\ne0$，纯迭代中下标为 $4k$ 和 $4k+2$ 的两条子列分别恒等于 $x_0$ 和 $-x_0$，故整列不收敛。

对任意 $x=(u,v)$，有 $\|Tx\|=\|x\|$，且 $\langle x,Tx\rangle=-uv+vu=0$。因此

$$
\|(1-\alpha)x+\alpha Tx\|^2
=\bigl((1-\alpha)^2+\alpha^2\bigr)\|x\|^2.
$$

逐步应用这个等式，对所有 $n\ge0$ 得

$$
\|x_n\|=\bigl((1-\alpha)^2+\alpha^2\bigr)^{n/2}\|x_0\|.
$$

每步的范数因子是 $\sqrt{(1-\alpha)^2+\alpha^2}$。因为 $(1-\alpha)^2+\alpha^2=2(\alpha-1/2)^2+1/2$，所以 $\alpha=1/2$ 时因子唯一地达到最小值 $1/\sqrt2$。若 $x_0=0$，则对所有参数，序列都恒为零，无须比较每步的比例。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 以 $Tx_n$ 为中间点，使用三角不等式及 $T$ 的非扩张性：

$$
\begin{aligned}
r_{n+1}
&\le \|x_{n+1}-Tx_n\|+\|Tx_n-Tx_{n+1}\|\\
&\le (1-\alpha)r_n+\|x_{n+1}-x_n\|\\
&=(1-\alpha)r_n+\alpha r_n=r_n.
\end{aligned}
$$

第二行用了 $x_{n+1}-Tx_n=(1-\alpha)(x_n-Tx_n)$，第三行用了式（5.3）。所以 $0\le r_N\le r_n$ 对 $0\le n\le N$ 都成立。由命题 5.8，

$$
(N+1)r_N^2\le \sum_{n=0}^N r_n^2
\le \frac{\|x_0-p\|^2}{\alpha(1-\alpha)}.
$$

除以 $N+1$ 后开平方，即得所求。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 先证闭性。若 $p_k\in\operatorname{Fix}(T)$ 且 $p_k\to p$，由 $C$ 闭可知 $p\in C$。利用 $Tp_k=p_k$ 及非扩张性，

$$
\|Tp-p\|\le \|Tp-Tp_k\|+\|p_k-p\|\le2\|p_k-p\|\longrightarrow0.
$$

故 $Tp=p$。不动点集包含其中每条收敛序列的极限，因此在欧氏空间中是闭集。

再证凸性。任取 $p,q\in\operatorname{Fix}(T)$、$t\in[0,1]$，置 $z=(1-t)p+tq$。由 $C$ 凸知 $z\in C$。非扩张性给出

$$
\|Tz-p\|\le\|z-p\|=t\|p-q\|,
\qquad
\|Tz-q\|\le\|z-q\|=(1-t)\|p-q\|.
$$

将引理 5.5 用于 $Tz-p$ 和 $Tz-q$，得到

$$
\begin{aligned}
\|Tz-z\|^2
&=(1-t)\|Tz-p\|^2+t\|Tz-q\|^2-t(1-t)\|p-q\|^2\\
&\le \bigl((1-t)t^2+t(1-t)^2-t(1-t)\bigr)\|p-q\|^2=0.
\end{aligned}
$$

所以 $z$ 也是不动点，故不动点集是凸集。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** $C$ 中两点的凸组合，如果给第二坐标为正的点分配了正权重，则组合的第二坐标仍为正；否则，得到的就是原点。因此 $C$ 凸。序列 $(1,1/k)$（$k\ge1$）在 $C$ 中，却收敛到不在 $C$ 中的 $(1,0)$，故 $C$ 不闭。

$T$ 将第二坐标为正的点仍映到第二坐标为正的点，并保持原点不变，所以 $T:C\to C$。对 $x=(u,v)$ 和 $y=(s,t)$，有

$$
\|Tx-Ty\|^2=(u-s)^2+\tfrac14(v-t)^2\le\|x-y\|^2.
$$

不动点必须有 $v/2=v$，即 $v=0$；在 $C$ 中只有原点符合这一条件。平均映射为 $A_\alpha(u,v)=(u,(1-\alpha/2)v)$，于是

$$
x_n=\bigl(1,(1-\alpha/2)^n\bigr)\longrightarrow(1,0).
$$

这里 $0<1-\alpha/2<1$，故每一项仍在 $C$ 中，但极限不在 $C$ 中，甚至不属于 $T$ 的定义域。这正是定理 5.9 中要求 $C$ 闭所排除的情形。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 代入 $Tx_n=-x_n$，得到

$$
x_{n+1}=(1-2\alpha_n)x_n
=\frac{(n+1)(n+3)}{(n+2)^2}x_n.
$$

由此可用归纳法得到 $x_n=(n+2)/[2(n+1)]$：$n=0$ 时等于 $1$，而把该式代入递推式，恰得到 $x_{n+1}=(n+3)/[2(n+2)]$。所以 $x_n\to1/2$，而 $1/2$ 不是 $T$ 的不动点。

由递推式，$|x_{n+1}-x_n|=2\alpha_n|x_n|\to0$；但 $|Tx_n-x_n|=2|x_n|\to1$。可见参数趋零时，步子变小并不意味着原规则的残差变小。

命题 5.6 的单步估计仍可用于每一步：以 $x_n$ 为初值，将当步参数 $\alpha_n$ 代入式（5.2）。加起来只能得到带权和

$$
\sum_{n=0}^N\alpha_n(1-\alpha_n)|Tx_n-x_n|^2\le |x_0|^2,
$$

其中参照的不动点是 $0$。命题 5.8 的证明可以除以同一个正常数 $\alpha(1-\alpha)$，这里的权重却趋于零，没有统一的正下界。因此不能由带权和的上界推出无权残差平方和的上界。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** $\alpha_n\ge3/4$，所以 $\sum_n\alpha_n$ 发散；而 $\alpha_n(1-\alpha_n)\le 1-\alpha_n=2^{-n-2}$，故后一个和有限。两种 $T_i$ 都是非扩张的，前者由截断正部的 Lipschitz 常数为一，后者是反号等距。在 $T_1$ 下，由于 $x_0=-1<0$ 且每一步乘的系数 $1-\alpha_n$ 为正，$x_n$ 始终为负，故
$$
x_n=-\prod_{j=0}^{n-1}(1-\alpha_j)\longrightarrow0.
$$
这里每个因子都不超过 $1/4$，所以乘积趋零，极限是 $T_1$ 的一个不动点。

在 $T_2$ 下，$x_{n+1}=(1-2\alpha_n)x_n=-(1-2^{-n-1})x_n$。故符号逐步翻转，绝对值等于 $\prod_{j=0}^{n-1}(1-2^{-j-1})$。对 $0\le s\le1/2$，有 $0\le-\log(1-s)=\int_0^s (1-t)^{-1}dt\le2s$，所以这个乘积的对数收敛到有限实数，乘积极限为正。奇偶子列因而趋于相反的两个非零数，不能收敛。同一列 $\alpha_n$ 对第一种映射可以成功，却对第二种失败；只控制 $\sum_n\alpha_n$ 不足以保证定理的结论。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 引理 6.1 保证 $x\in C$，于是 $Tx$ 有定义。令 $u=Tx+w$，$e_n=x_n-Tx_n-w$，其中 $\|e_n\|\to0$。因为 $x_n-u=(Tx_n-Tx)+e_n$，有
$$
\|x_n-u\|\le\|x_n-x\|+\|e_n\|.
$$
又因 $(x_n)$ 有界，
$$
\limsup_{n\to\infty}\bigl(\|x_n-u\|^2-\|x_n-x\|^2\bigr)\le 0.
$$
但展开左边可得 $\|x-u\|^2+2\langle x_n-x,x-u\rangle\to\|x-u\|^2$。故 $x=u=Tx+w$，即 $x-Tx=w$。只用 $u$ 作范数中的参照向量，没有把 $u$ 送进映射 $T$，所以无须先证明 $u\in C$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 每个 $\alpha_n\le1/2$，故
$$
S_N=\sum_{n=0}^N\alpha_n(1-\alpha_n)
\ge \frac12\sum_{n=0}^N \frac1{\sqrt{n+4}}
\ge \frac12\int_0^{N+1}\frac{dt}{\sqrt{t+4}}
=\sqrt{N+5}-2.
$$
第二个不等式使用被积函数递减；右侧对 $N\ge0$ 为正并趋于无穷。于是定理 6.4 适用，将该估计代入式（6.2）即得所求。这是原映射方程的残差 $\|Tx_N-x_N\|$ 的上界，为 $O(N^{-1/4})$，并不是到某个不动点的范数距离或其收敛速度。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 由定理 6.4 的证明，$(x_n)$ 有界且 $\|x_n-Tx_n\|\to0$。由额外紧性，$(Tx_n)$ 有一条范数收敛子列 $Tx_{n_j}\to p$。残差趋零意味着 $x_{n_j}\to p$ 同样在范数下成立。$C$ 闭，所以 $p\in C$，再由非扩张性，
$$
\|Tp-p\|\le\|Tp-Tx_{n_j}\|+\|Tx_{n_j}-p\|
\le\|p-x_{n_j}\|+\|Tx_{n_j}-p\|\to0 .
$$
故 $p\in F$。式（6.3）表明 $\|x_n-p\|$ 单调不增，而它的子列趋零，所以整列强收敛到 $p$。这里不是从有界的轨道本身抽取范数收敛子列，而是在映射的像里借额外紧性抽取，再用残差把它传回轨道。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 令 $d_n=\|x_n-p_n\|$。因 $p_n\in F$ 且序列 Fejér 单调，有 $d_{n+1}\le\|x_{n+1}-p_n\|\le d_n$，故 $d_n$ 有极限。对 $m\ge n$，将式（6.1）用于 $p_m=P_Fx_m$ 及候选 $p_n\in F$，得 $\langle x_m-p_m,p_n-p_m\rangle\le0$。于是
$$
\|p_m-p_n\|^2\le \|x_m-p_n\|^2-\|x_m-p_m\|^2
\le d_n^2-d_m^2.
$$
因此 $(p_n)$ 是范数柯西列，在非空闭子集 $F$ 中有范数极限 $p$。

若 $x_n\rightharpoonup q\in F$，对每个 $n$ 应用投影不等式得 $\langle x_n-p_n,q-p_n\rangle\le0$。这里 $x_n-p_n\rightharpoonup q-p$ 且有界，$q-p_n$ 按范数趋于 $q-p$；用 Cauchy–Schwarz 先把第二因子换成 $q-p$ 再取弱极限，得 $\|q-p\|^2\le0$。所以 $p=q$。结论是投影序列强收敛，并不需要轨道本身也强收敛。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 记 $p=P_Ma$、$m_n=P_Mx_n$、$v_n=x_n-m_n$。正交投影线性，且 $P_M m_n=m_n$。由式（7.1），
$$
m_{n+1}-p=(1-\alpha_n)(m_n-p),\qquad v_{n+1}=\alpha_n(a-p).
$$
对 $\alpha_n=1/(n+2)$，连续相乘的因子 $(j+1)/(j+2)$ 望远镜相消。于是对 $n\ge1$，
$$
P_Mx_n=p+\frac{P_Mx_0-p}{n+1},\qquad x_n-P_Mx_n=\frac{a-p}{n+1}.
$$
两项分别趋于 $p$ 和 $0$，故 $x_n$ 确实强收敛到 $P_Ma$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 令 $d_n=\|x_n-x_{n-1}\|$（$n\ge1$）。因 $\alpha_n=1/(n+2)$，有 $1-\alpha_n=(n+1)/(n+2)$ 且 $|\alpha_n-\alpha_{n-1}|=1/[(n+1)(n+2)]$。将式（7.3）乘以 $n+2$ 得
$$
(n+2)d_{n+1}\le(n+1)d_n+\frac{L}{n+1}.
$$
从 $1$ 加到 $n$，得到 $(n+2)d_{n+1}\le2d_1+L\sum_{j=1}^n 1/(j+1)\le 2d_1+L\log(n+1)$，最后一步用 $1/t$ 的递减性和积分比较。定理 7.2 的证明中给出 $\|x_n-Tx_n\|\le d_{n+1}+\alpha_nL$，代入便得题给的估计。

这个估计针对残差；若没有一个额外不等式把到选中点的距离用残差控制，不能据此估计 $\|x_n-p\|$。例如 $T=I$ 时，任意 $x_n$ 的残差恒为零，但只要 $x_0\ne a$，对这组参数，公式 $x_n-a=(x_0-a)/(n+1)$ 就说明有限步时仍有正距离。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 若只去掉 $\alpha_n\to0$，可取 $H=C=\mathbb R$、$T(x)=0$、$a=1$ 和 $\alpha_n=1/2$。此时 $\sum_n\alpha_n=+\infty$，总变动之和为零，但从第一步起 $x_n=1/2$，不是 $P_Fa=0$。

若只去掉 $\sum_n\alpha_n=+\infty$，令 $H=C=\mathbb R$、$T(x)=x$、$a=1$、$x_0=0$，且 $\alpha_n=2^{-n-2}$。这列参数递减到 $0$，总变动之和为 $\alpha_0=1/4$，但它的和有限。此时 $F=\mathbb R$、$P_Fa=1$，而
$$
x_n-1=-\prod_{j=0}^{n-1}(1-\alpha_j).
$$
由 $-\log(1-\alpha_j)\le 2\alpha_j$（各 $\alpha_j\le1/2$），乘积极限严格为正。所以迭代虽有极限，却不趋于锚点 $1$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 记 $a_k=1/(k+2)$、$b_k=1/(k+2)^2$。两列都趋零，而 $\sum_k a_k=+\infty$，故前两条成立。每对相邻项的差 $|\alpha_{2k+1}-\alpha_{2k}|=a_k-b_k$ 的和发散，因为 $\sum_k b_k<\infty$，所以总变动条件不成立。

由 $x_{n+1}=\alpha_n-(1-\alpha_n)x_n$，两步合并得到
$$
x_{2k+2}=b_k-(1-b_k)a_k+(1-b_k)(1-a_k)x_{2k}.
$$
令 $u_k=x_{2k}+1$、$\beta_k=1-(1-b_k)(1-a_k)$，则 $u_{k+1}=(1-\beta_k)u_k+2b_k$。注意 $\beta_k\ge a_k$ 且 $0<\beta_k<1$，所以 $\sum_k\beta_k$ 发散。对绝对值使用引理 7.1 第一部分（误差 $2b_k$ 可求和），得到 $u_k\to0$，即 $x_{2k}\to-1$。然后 $x_{2k+1}=a_k-(1-a_k)x_{2k}\to1$。锚点影响虽逐次减小且总量发散，但对奇偶步的不平衡足以维持折返。这个例子说明不能仅凭前两条给出定理里的强收敛保证，并不说明每一种收敛步长都必须满足总变动有限。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 从 $x_0=y_0$ 开始另外定义一条精确的 Halpern 轨道 $(x_n)$。对两条更新取差，锚点相同，由非扩张性有
$$
\|y_{n+1}-x_{n+1}\|
\le(1-\alpha_n)\|Ty_n-Tx_n\|+\|e_n\|
\le(1-\alpha_n)\|y_n-x_n\|+\|e_n\|.
$$
因 $\sum_n\alpha_n=+\infty$ 且误差的范数和有限，由引理 7.1 第一部分得 $\|y_n-x_n\|\to0$。定理 7.2 给出 $x_n\to P_Fa$，于是用三角不等式得 $y_n\to P_Fa$。必须知道 $y_n$ 始终在 $C$ 中，因为误差可能把一个凸组合推出 $C$，而题中的 $T$ 只在 $C$ 上定义，下一步可能根本没有意义。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解 8.1。** 三个前缀面是顶点 $\{e_0\}$、边 $\{e_0,e_1\}$ 的凸包、整个三角形。它们的重心分别为 $(1,0,0),(1/2,1/2,0),(1/3,1/3,1/3)$。权重依次为
$$
1(1/2-1/3)=1/6,\qquad
2(1/3-1/6)=1/3,\qquad
3(1/6-0)=1/2 .
$$
它们非负且相加为 $1$。第一坐标组合为 $1/6+1/6+1/6=1/2$，第二坐标为 $1/6+1/6=1/3$，最后为 $1/6$，从而恢复原点。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解 8.2。** 按从左到右走，每遇一个端点标签不同的子区间就翻转当前标签；开始为 $0$，最后为 $1$，因此翻转次数只能是奇数。也可以在每个子区间上数标签 $1$ 的端点：两端不同的子区间恰贡献一次，一样的贡献零或二次；全局每个内部的标签 $1$ 端点计两次，而边界恰有一个标签 $1$ 端点，计一次。后一个算法直接展示了与高维内部面相同的模二抵消。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解 8.3。** 对单位 $w\in L$，其坐标和为零且不全为零，至少一项严格为负。正向射线先在某个负分量最大的绝对值处遇到零坐标，因此
$$
r(w)=\bigl[(m+1)\max_i(-w_i)\bigr]^{-1}.
$$
它在 $L$ 中的单位球面上是正的连续函数，因球面紧而有正下界和有限上界。对 $0\le s\le1$，将单位球的点 $sw$ 映到 $c+s r(w)w$，原点映成 $c$。对不等于 $c$ 的点 $x\in\Delta_m$，令 $w=(x-c)/|x-c|$，其逆像就是 $(|x-c|/r(w))w$。这些式子在原点或重心处的连续性由 $r(w)$ 的两侧统一界得到。因此是同胚。闭球中的连续自映射可由这个同胚换到 $\Delta_m$，定理 8.2 的不动点再映回去，便得到闭球版本；换球心与半径仅需平移和缩放。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解 8.4。** 各坐标非负是闭凸约束，且 $x\mapsto\sum_j x_j$ 是 $\ell^1$ 上连续线性泛函，故其等于 $1$ 也是闭凸约束。右移保持非负与总和，且保 $\ell^1$ 距离，因此是连续自映射。若 $x=Tx$，第一坐标必为零，再依次推出每个坐标都为零，和不可能等于 $1$。而对标准基向量 $e_j\in C$，有 $Te_j=e_{j+1}$；这些向量两两距离 $2$，没有收敛子列，故像不相对紧。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解 8.5。** 单位圆周闭且紧，取负映到圆周本身、连续，且只有原点可能满足 $x=-x$，而原点不在圆周。缺少的是凸性。第二个例子 $S((0,1))=(1/2,1)$，其在原环境 $\mathbb R$ 的闭包 $[1/2,1]$ 紧。映射连续且留在 $(0,1)$ 内，但 $x=(1+x)/2$ 只可能在 $x=1$ 成立，而 $1$ 被域排除。缺少的是作用域的闭性；用紧像取到的极限不一定留在原域。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解 9.1。** $x=\lambda(3+\sqrt{|x|})$ 且 $0\le\lambda\le1$ 首先给 $x\ge0$，然后给 $x\le3+\sqrt x$。若 $x>6$，则 $3<x/2$ 且 $\sqrt x<x/2$，两者相加矛盾。故 $0\le x\le6$ 为统一界。$T$ 连续，且在 $\mathbb R$ 中把有界集送到有界、因而相对紧的集，定理 9.1 可用。直接令 $y=\sqrt x\ge0$，固定点式变成 $y^2-y-3=0$，唯一非负根为 $(1+\sqrt{13})/2$，所以 $x=(7+\sqrt{13})/2$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解 9.2。** $x=\lambda(x+1)$ 在 $0\le\lambda<1$ 时给 $x=\lambda/(1-\lambda)$。随着 $\lambda$ 从下方趋于 $1$，它发散，故 (9.1) 的集合无界。映射 $T$ 连续，在有限维实空间送有界集到有界集，已满足紧性要求，但缺少统一先验界。原式 $x=x+1$ 无法成立，故确实没有固定点。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解 9.3。** $g,K,F$ 连续，且 $|F(s,z)|=|z|^{1/2}$，可取 $b_0=0,b_1=1,p=1/2$。又 $M_K=\sup_{0\le t\le1}\int_0^1 ts\,ds=1/2$，故定理 9.3 保证存在连续解。(9.3) 给 $r\le1+\tfrac12\sqrt r$，前述统一界可取 $\max(2,(2\cdot1/2)^2)=2$。另一方面，直接把 $t$ 提出积分，任何解都形如 $u(t)=1+ct$，其中 $c=\int_0^1 s\sqrt{|u(s)|}\,ds\ge0$。因此标量条件为
$$
c=\int_0^1 s\sqrt{1+cs}\,ds,\qquad 0\le c\le1 .
$$
反过来只要 $c$ 满足这个关系，$1+ct$ 就确实代回原积分方程。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解 9.4。** 在 $t<\tau$ 时 $u_\tau(t)=0$、导数为零；在 $t>\tau$ 时导数为 $(t-\tau)/2$，恰为 $\sqrt{u_\tau(t)}$。两侧导数在 $\tau$ 处都趋于零，函数和导数可拼成 $C^1$ 解，且在 $t=0$ 取值为零。函数 $z\mapsto\sqrt{\max(z,0)}$ 在零附近不局部 Lipschitz：对 $z>0$，与 $z=0$ 的差商为 $1/\sqrt z$，无上界。可以取不同的 $\tau$，得同一初值的不同解；这不违背命题 9.4 的存在性结论。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解 9.5。** 连续性和有界集上的相对紧性仍由定理 9.3 的同一步成立。对 $u=\lambda Tu$，有
$$
(1-M_Kb_1)\|u\|_\infty\le\|g\|_\infty+M_K b_0 .
$$
由于左边系数为正，得到统一先验界，再用定理 9.1 即得存在性。所给正弦例子有 $M_K=1,b_0=1,b_1=0$，符合增长假设。但常值函数 $u(t)=c$ 由 $T$ 映到常值 $\sin(10c)$，而 $T0=0$。它们的最大范数距离比 $|\sin(10c)|/|c|$ 在 $c\to0$ 时趋于 $10$，所以这个 $T$ 不是最大范数下的收缩映射。

</div>
