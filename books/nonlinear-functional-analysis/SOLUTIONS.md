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

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** $A=F'(0)=1$、$S=1$，闭球上 $|1-SF'(x)|=2|x|\le1/2$，取 $q=1/2$。目标条件是 $|y|<(1-1/2)/4=1/8$。实际在闭区间上 $F'(x)=1+2x\ge1/2>0$，像为 $[F(-1/4),F(1/4)]=[-3/16,5/16]$，确实大于保证区间。这是球内估计保守所致，不是公式失效。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** $A=2,S=1/2$，于是 $|1-SF'(x)|=|x|\le1/4$，可取 $q=1/4$。条件 $|y|/2<(3/4)(1/4)=3/16$ 即 $|y|<3/8$。逆的 Lipschitz 常数可取 $(1/2)/(3/4)=2/3$。这是对该保证区间内任何两组目标均成立的界。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 基点导数为 $I$，所以 $S=I$。$DF=\begin{pmatrix}1&2x_2\\0&1\end{pmatrix}$，在无穷范数下 $I-DF$ 的算子范数是 $2|x_2|\le1/4$。目标保证域 $\|y\|_\infty<(3/4)(1/8)=3/32$。实际逆式是 $(y_1-y_2^2,y_2)$，其导数为 $\begin{pmatrix}1&-2y_2\\0&1\end{pmatrix}$，正是相应 $x_2=y_2$ 处 $DF$ 的矩阵逆。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** $F$ 在实线上严格递增且满射，故逆为实立方根。但对 $h\ne0$，在原点的逆差商 $\sqrt[3]{h}/h=|h|^{-2/3}$ 趋于无穷，故没有有限线性导数，也不局部 Lipschitz。前章的基点可逆导数是充分条件，不能把无导数逆排除在存在逆的情况之外。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** $y=1/10$ 在 $(-1/8,1/8)$ 内，试探值也在闭球内。$F(1/8)=1/8+1/64=9/64$，故残量为 $|9/64-1/10|=13/320$。由 $S=1,q=1/2$，坐标误差至多 $(13/320)/(1/2)=13/160$。无需先算 $y$ 的真实原像。

</div>

<div data-mb-solution="ch10-ex06-answer" data-mb-for="ch10-ex06">

**解 10.6。** $T$ 是有界线性算子，因为 $\|Tu\|_\infty\le\|u\|_\infty$。逐点乘法在一致范数下是连续双线性映射，故 $F(\lambda,u)=u+\lambda Tu+u^2-2$ 光滑。基点有 $F(0,1)=0$，关于 $u$ 的导数为 $3I$，由定理 10.4 得局部唯一光滑解曲线。对方程求一次导数，在零处得到 $3u'(0)+T1=0$，故 $u'(0)(s)=-s/3$。

求两次导数并在零处取值，得
$$
3u''(0)+2Tu'(0)+2[u'(0)]^2=0.
$$
其中 $(Tu'(0))(s)=-s^2/6$，而 $[u'(0)(s)]^2=s^2/9$。合并给 $u''(0)(s)=s^2/27$。这两个导数都作为 $C([0,1])$ 的元素给出。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 取 $S=1$，有 $|1-SF'(x)|=|\cos x|/2\le1/2$，故逆 Lipschitz 常数可取 $2$。$y=0$ 的原像是 $0$，$F'(0)=3/2$，所以逆的导数为 $2/3$。一个点的导数可以严格小于整个实线上适用的统一界。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 有 $x-2\le F(x)\le x+2$，所以在两端分别趋于负、正无穷；连续性和介值定理给满射。$F'(0)=3>0$、$F'(\pi)=-1<0$，说明它既不是递增也不是递减。连续实函数若单射必严格单调（否则由介值定理出现重复值），所以此函数不单射。在原点导数不为零，因而仍有一个局部 $C^1$ 逆。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 对差向量 $d$，有 $\langle d+2Jd,d\rangle=\|d\|^2$，且 $\|d+2Jd\|=\sqrt5\|d\|$，故 $m=1,L=\sqrt5$。取 $\gamma=m/L^2=1/5$，更新差为 $(4/5)d-(2/5)Jd$，实际因子为 $\sqrt{16/25+4/25}=2/\sqrt5$，达到证明给的界。定理对逆给 $1/m=1$，而确切的 $\|Ad\|=\sqrt5\|d\|$ 说明真实逆范数是 $1/\sqrt5$，所以逆界在此并不尖锐。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 若 $F(s,t)=(1,0)$，范数给 $e^s=1$、$s=0$，方向给 $t=2k\pi$，$k\in\mathbb Z$。任一非零平面点可选其长度的对数为 $s$、任一极角为 $t$，故像恰是去掉原点的平面。正行列式只是在每个具体点附近给可逆的线性近似，不能禁止走过完整一圈后回到同一个像点。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** $F'(x)=1+3x^2$ 无界，所以由可微函数的差商可知它不可能全局 Lipschitz。但对 $x>x'$，$F(x)-F(x')\ge x-x'$（因为三次方递增），故严格递增且反向距离不超过正向差。并且 $F(x)\to\pm\infty$ 当 $x\to\pm\infty$，连续性与介值定理给满射；这一步替代了全局收缩证明。既已满射，距离比较立即给全局逆是 $1$-Lipschitz。

</div>


## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 当 $\lambda=1/4$，距离界要求 $x_*$ 与 $c$ 距离不超过 $1/4$，只能取 $c$。这时 $\varepsilon/\lambda=3$，任何其他点的值都大于 $f(c)-3=-9/4$，故 $c$ 合格。当 $\lambda=2$，距离限制不再排除其他点，而斜率界为 $3/8$。$a$ 合格；若取 $b$，用 $y=a$ 得所需的 $0>1/2-3/8$ 不成立；取 $c$ 时同样有 $0>3/4-3/8$ 不成立。故两种情形分别只有 $c$ 与 $a$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 函数连续且有限，下确界为零，$f(x_0)=1/4=\inf f+\varepsilon$。但 $1/j$（$j\ge2$）在该空间内是没有空间内极限的 Cauchy 序列，故不完备。这里 $\delta=\varepsilon/\lambda=1/2$。给任意 $x_*\in(0,1)$，选 $0<y<x_*$，则
$$
f(y)+\delta d(x_*,y)=x_*-(1-\delta)(x_*-y)< f(x_*).
$$
所以任意候选点都违背第三条，说明完备性在这个定理中确实不可删。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 若 $x_*\ne0$，取 $y=0$，第三条要求 $0>|x_*|-(\varepsilon/\lambda)|x_*|>0$，矛盾。故只能取零；零显然满足该不等式。这里直接使用的是距离版变分原理，只要求下半连续，不要求导数存在。在零点不可微并不妨碍不等式成立，只是不能套用可微情形的梯度结论。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 写 $\delta=1/\lambda$。对于 $y>x_*$，指数函数严格增加，不等式自动成立；对于 $y=x_*-h$、$h>0$，它等价于
$$
e^{x_*}\frac{1-e^{-h}}{h}<\delta\qquad(h>0).
$$
分式对每个 $h>0$ 都小于一，且在 $h\downarrow0$ 时趋于一，所以此条件恰等价于 $e^{x_*}\le1/\lambda$。再结合 $f(x_*)\le1$ 和距离界，候选点恰为 $[-\lambda,-\log\lambda]$（$\lambda>1$ 时非空）。定理只控制距离不超过 $\lambda$，不是统一不超过一；当 $\lambda>e$，所有候选点都比一更远。令 $\lambda\to\infty$ 压斜率时，候选点必须逃向负无穷。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 闭子集在继承度量下完备。给定 $y\in C$，由凸性 $x_*+t(y-x_*)\in C$（$0<t\le1$）。把这一点代入（12.1），除以 $t$ 后令 $t\downarrow0$，便有 $Df(x_*)[y-x_*]\ge-\delta\|y-x_*\|$。当 $y=x_*$ 时两边均为零。这个论证不能任意反转方向：例如 $C=[0,\infty)$、$f(x)=x$ 时，$x_*=0$ 是真正的最小点且所有可行方向的导数非负，而它在全空间的导数恒为一，范数不能压小。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 任一连接 $-1$ 与 $1$ 的连续路线都经过零，故 $\Phi\ge F(0)=1$；沿区间 $[-1,1]$ 的路线最大值就是一，故 $c=1$。若 $F(x_j)\to1$，由 $F(x)\to\infty$ 当 $|x|\to\infty$，序列有界，从而有收敛子列；故 Palais–Smale 条件成立。$F'(x)=4x(x^2-1)$，临界值为一的只有 $x=0$，它是严格局部极大而非局部极小。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 任一路线的标量坐标 $s$ 从 $-1$ 到 $1$，故必经 $s=0$，那里 $F=1+\|w\|^2\ge1$。沿 $w=0$ 的线段恰达到最大值一，故 $c=1$。计算
$$
\nabla F(x)=4s(s^2-1)e+2w.
$$
设 $F(x_j)\to1$ 且梯度范数趋零，则由能量有界，标量 $s_j$ 有界；由梯度的垂直分量，$\|w_j\|\to0$。取标量的收敛子列，便得到整个状态的强收敛子列。这里使用的是能量与梯度共同限制后的紧性，不是整个 Hilbert 球的紧性。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 任一路线都在某个有限高度经过 $x=0$，那里的函数值为 $1+e^{-y}>1$，故 $c\ge1$。取折线路径 $(-1,1)\to(-1,Y)\to(1,Y)\to(1,1)$，$Y\ge1$，两条竖段的值至多 $e^{-1}$、横段的最大为 $1+e^{-Y}$，让 $Y\to\infty$ 得 $c=1$。但 $\partial_yF=-e^{-y}$ 在任何有限点都非零，所以不存在临界点。序列 $(0,j)$ 的函数值趋一、梯度范数趋零，却无收敛子列，正好是该水平 Palais–Smale 条件失败的见证。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 旧最高时刻是 $1/4,3/4$，值均为二。$\nabla F=(1,1)$，而 $v$ 在这两点的第二分量分别为 $1,-1$，故（13.1）右端为一。置 $z=\sin(2\pi t)$，它遍历 $[-1,1]$，变形后的评分是 $2z^2+sz$。这个凸二次函数在端点取最大，所以 $\Phi(\gamma+s v)=2+s$（$s>0$）。虽说旧最高点之一的值降到了 $2-s$，另一个却升到了 $2+s$；控制一个最高点不等于控制最大值。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 梯度为 $4(\|x\|^2-1)x$。在水平零上，取一个正交归一序列 $u_j$；它的函数值与梯度都恒为零，而不同向量之间距离为 $\sqrt2$，没有强收敛子列。对水平一，若 $F(x_j)\to1$ 且梯度趋零，记 $r_j=\|x_j\|$。前者说明 $|r_j^2-1|\to1$，后者说明 $4r_j|r_j^2-1|\to0$，所以 $r_j\to0$，整个序列强收敛到零。紧性可以在一个水平成立而在另一个水平失败。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解。** 由平行四边形等式，可比较的中点范数至多 $\sqrt{1-\varepsilon^2/4}$。取 $x=(\sqrt{1-\varepsilon^2/4},\varepsilon/2)$、$y=(\sqrt{1-\varepsilon^2/4},-\varepsilon/2)$，两点都为单位点、距离恰为 $\varepsilon$，中点达到该上界。所以
$$
\delta_{\ell^2_2}(\varepsilon)=1-\sqrt{1-\varepsilon^2/4}
=\varepsilon^2/8+O(\varepsilon^4).
$$
对 $\varepsilon=2$，两个点互为反点，中点范数确实为零。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解。** 展开并合并奇数次交叉项，左侧为 $(a^4+6a^2b^2+b^4)/8$，右侧为 $(a^4+b^4)/2$，差为 $3(a^2-b^2)^2/8$。因此标量取等恰为 $|a|=|b|$。对函数，积分后的余项是非负函数 $3(f^2-g^2)^2/8$ 的积分，取等当且仅当 $|f|=|g|$ 几乎处处；不要求处处取同一个符号。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解。** $p=3/2$ 时 $p(p-1)=3/4$、$2-p=1/2$。在两个单位球点距离至少一时，(14.3) 的右侧至少是 $3/(32\sqrt2)$。故中点范数的 $3/2$ 次幂至多 $1-3/(32\sqrt2)$；从 $(1-t)^{2/3}\le1-(2/3)t$ 得中点范数至多 $1-1/(16\sqrt2)$。所以内缩下界为 $1/(16\sqrt2)$，这是由本章估计保证的常数，不必等于该空间的精确凸性模。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解。** 在 $\ell^1_2$ 取 $(1,0)$ 与 $(0,1)$，距离二，中点 $(1/2,1/2)$ 的一范数仍为一。在 $\ell^\infty_2$ 取 $(1,1)$ 与 $(1,-1)$，距离亦为二，中点 $(1,0)$ 的最大范数为一。两端空间都连严格凸性也不满足，而一致凸蕴含严格凸。因此尽管 $1<p<\infty$ 的每个内部指数都有正的模下界，这些界不能保住一个足够延伸到端点的正亏量。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解。** 在 $t=0$ 附近对称展开给
$$
R_t^p=(1+t)^p+(1-t)^p
=2+p(p-1)t^2+O(t^4).
$$
所以 $R_t=2^{1/p}(1+(p-1)t^2/2+O(t^4))$。归一化后中点是 $(1,1)/R_t$，亏量为 $(p-1)t^2/2+O(t^4)$。两点距离是 $2^{1+1/p}|t|/R_t=2|t|+O(|t|^3)$，记为 $\varepsilon_t$ 后亏量为 $(p-1)\varepsilon_t^2/8+O(\varepsilon_t^4)$。若存在统一的正数 $C$ 使亏量总不小于 $C\varepsilon_t^\gamma$，其中 $\gamma<2$，则用 $t\to0$ 得左右比值趋于零，矛盾。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解。** 写投影为 $t(1,3)$。沿直线的一阶条件为 $(x_1-t)^3+3(x_2-3t)^3=0$。令 $c=3^{1/3}$，由实立方根得 $t=(x_1+c x_2)/(1+3c)$。取 $x=(1,c^{1/3})$，这个方向实现对偶向量 $(1,c)$ 在 $\ell^4$ 归一化下的范数，所以
$$
\|P_Cx\|_4/\|x\|_4
=\frac{\|(1,3)\|_4\,\|(1,c)\|_{4/3}}{1+3c}>1.
$$
因为使 Hölder 在 $(1,3)$ 处取等的正对偶方向应与 $(1,27)$ 同向，而 $(1,c)$ 不满足。投影保持原点，因此这个范数比就是题目所问的距离放大。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解。** 任意 $y\in C$ 满足 $\|x-y\|\ge\|x\|-\|y\|\ge\|x\|-r$。取 $z=(r/\|x\|)x$，则 $\|z\|=r$，并且 $\|x-z\|=(1-r/\|x\|)\|x\|=\|x\|-r$，恰到下界。这个球是非空闭凸集，定理 15.1 保证距离最小点唯一，故 $P_Cx=z$。得到公式无需空间具有内积；这里对称性来自范数的伸缩性质。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解。** 写 $z=P_Cx$。对任意 $y\in C$，点 $z+t(y-z)$（$0\le t\le1$）仍在 $C$；将平方距离在 $t=0$ 处取右导数，给 $-2\langle x-z,y-z\rangle\ge0$。因此
$$
\|x-y\|^2=\|x-z\|^2+\|y-z\|^2
                 -2\langle x-z,y-z\rangle
\ge d^2+\|y-z\|^2.
$$
若 $\|x-y\|\le R$，即可得 $\|y-z\|\le\sqrt{R^2-d^2}$。相比 (15.1) 在 $p=2$ 的估计，利用内积夹角条件正好省掉了前面的因子二。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解。** 写 $q=p/(p-1)<\infty$。由 $\ell^p$ 的对偶表示，每个连续线性泛函都由某个 $a\in\ell^q$ 给出，且它在 $e_n$ 上的值是 $a_n$。由于 $\sum_n|a_n|^q<\infty$，有 $a_n\to0$，故 $e_n\rightharpoonup0$。但每个 $\|e_n\|_p=1$，不趋于弱极限的范数零，故没有强收敛。缺的正是定理 15.2 的范数收敛前提，而不是空间的一致凸性。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解。** 到常数 $t$ 的距离四次幂是 $(3t^4+(1-t)^4)/4$，在 $t=0$ 的导数为负、在 $t=1$ 的导数为正。由严格凸性，唯一的最小点在 $(0,1)$，且导数为零，即 $3t^3=(1-t)^3$。解得 $t=1/(1+\sqrt[3]3)$，约为 $0.409$，而 $f$ 的平均值是 $1/4$。这个例子把 (15.2) 的幂权区别落实到一个标量拟合上：$p=4$ 时，距离较大的少数取值在导数中有三次幂权重。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1。** 两点输出差为 $a(x-y)$，故单调恰为 $a\ge0$。这时解 $z=x+\lambda(ax+b)$ 得 $J_\lambda z=(z-\lambda b)/(1+\lambda a)$。分母严格正，每个实数 $z$ 都能解出，因此由 Minty 满射判定极大。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2。** 原图只含 $(x,0)$，$x\in[0,1]$，故单调。预解式只在 $z\in[0,1]$ 时有 $x=z$，其余无解，所以不是极大单调。一个扩张是全实轴的零关系，预解式为恒等映射；另一个是区间的法锥关系，在内点输出零、左端输出非正数、右端输出非负数，预解式为截断投影 $z\mapsto\min(1,\max(0,z))$，由练习 16.4 可知极大。两扩张都含原图，但彼此不同。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3。** $A$ 是九十度旋转，$\langle h,Ah\rangle=0$ 对任意 $h$ 成立，故单调且不可能强单调（强单调需该内积有严格正倍数的 $\|h\|^2$ 下界）。因 $A^2=-I$，$J_\lambda=(I-\lambda A)/(1+\lambda^2)$。分子作用后范数平方恰乘 $1+\lambda^2$，故 Lipschitz 常数是 $1/\sqrt{1+\lambda^2}<1$。这就是预解式严格压缩而原关系不强单调的反例。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4。** 当 $u\in N_C(x),v\in N_C(y)$，把 $y$、$x$ 分别代入两条法向不等式并相加，可得 $\langle x-y,u-v\rangle\ge0$。对任意 $z$，令 $x=P_Cz$；投影的变分不等式 $\langle z-x,y-x\rangle\le0$ 对 $y\in C$ 成立，故 $(z-x)/\lambda\in N_C(x)$。这给每个 $z$ 的解，且由单调性知唯一；于是 $J_\lambda=P_C$，Minty 判定 $N_C$ 极大。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5。** 两边分别为 $\theta^2\|z-w\|^2$ 和 $\theta\|z-w\|^2$，不等式由 $\theta^2\le\theta$ 得到。图参数化为 $(\theta z,(1-\theta)z/\lambda)$。若 $\theta>0$，消去 $z$ 就有 $A(x)=((1-\theta)/(\lambda\theta))x$；若 $\theta=0$，所有第一坐标为零，第二坐标遍历 $H$，故 $A(0)=H$ 而其它点不在域内。两种情况的极大性均来自定理的全域表示。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1。** 预解式保持非零点的符号并将绝对值减去 $\lambda$，若绝对值不足 $\lambda$ 则直接变零。归纳得 $|x_n|=(|x_0|-n\lambda)_+$，故最少步数为 $\lceil |x_0|/\lambda\rceil$（$x_0=0$ 时为零）。该例达到有限步并不意味着一般只能证明弱收敛的近端法必然有限步。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2。** 预解式为 $qx$，$q=1/(1+\lambda\alpha)\in(0,1)$。实际迭代 $x_{j+1}=qx_j+e_j$ 确满足误差约束，且 $\sum_j e_j<\infty$。由命题 17.5，解为误差和 $\sum_{j=0}^{n-1}q^{n-1-j}e_j$ 并趋零。每项非负，故 $x_n\ge e_{n-1}=n^{-2}$ 对 $n\ge1$；这不能被任何 $C r^n$（固定 $C<\infty,\ 0<r<1$）从上控制。因此精确步的几何收缩不会自动把慢误差变成几何小量。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3。** $J_{\lambda_n}x=x/(1+\lambda_n)$，故 $x_n=x_0\prod_{j=0}^{n-1}(1+\lambda_j)^{-1}$。由 $\log(1+\lambda_j)\le\lambda_j$ 及 $\sum_j\lambda_j=1$，绝对值至少为 $|x_0|e^{-1}>0$。乘积随 $n$ 单调且有正下界，因此趋于一个非零缩放。这里违背了统一的正步长下界；步长缩小得太快时，累计的前进力量可能有限。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4。** 在原点法锥是非正半轴，所以 $u=-7/8\in A(0)$。隐式残差为 $|0-7/8+1|=1/8$，于是给出 $1/8$ 的误差上界。实际预解式是投影且 $J_1(-1)=0$，所以候选的点误差为零。若候选位置改成 $1/8$，它在半轴内部，法锥只能取零；所选 $u$ 不是合法的图值。此时形式上的隐式残差甚至为零，而点误差为 $1/8$；残差上界公式必须以伴随值确属图为前提。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5。** 在实轴上令 $A(x)=\{0\}$，它的预解式恒等，因此全域、极大单调。令 $x_0=0$、$x_{n+1}=x_n+1/(n+1)$，则实际近端误差是 $e_n=1/(n+1)$，它趋零且误差平方可和。但 $x_n$ 是调和级数的部分和，趋向正无穷而不收敛。这里逐步误差没有被原映射抵消，可以同向累积；可和性正是定理用来保证整条轨迹有界并使尾部漂移消失的条件。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** $\langle Jh,h\rangle=0$，所以 $\langle Au-Av,u-v\rangle=\|u-v\|^2$，为严格单调。又 $\langle Au,u\rangle/\|u\|=\|u\|\to\infty$，满足强制性；线性矩阵有界且连续，满足其余条件。因 $J^2=-I$，有 $(I+J)(I-J)=2I$，所以 $u=(I-J)f/2$。单调配对只读矩阵的对称部分，反对称部分在 $h$ 与自身的配对中消失，因此严格单调并不要求 $A$ 对称。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** $\operatorname{sgn}$ 是非降函数，故 $(A(x)-A(y))(x-y)\ge(x-y)^2$，严格单调。非零 $x$ 有 $A(x)x/|x|=|x|+1\to\infty$，也显然将有界集送到有界集。但是它的值域为 $(-\infty,-1)\cup\{0\}\cup(1,\infty)$，不含 $1/2$。失败的是半连续于直线：取基点 $0$，以 $1$ 作变化和配对方向，$A(t)$ 单侧极限为 $\pm1$，并不都趋于 $A(0)=0$。这个跳跃正是值域里空档的来源。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** $\tanh x$ 连续且严格递增，所以单调、半连续，并将有界集送到有界集，甚至全轴上有界。但 $A(x)x/|x|=\tanh|x|\to1$，不是 $+\infty$，强制性不成立。值域是 $(-1,1)$，例如 $Au=2$ 没有解。有限维证明中，对这个负载找不到一个足够大的共同球面，使残差在两端都指向外侧。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 令 $A(x)=x+1$ 若 $x<-1$，$A(x)=0$ 若 $-1\le x\le1$，$A(x)=x-1$ 若 $x>1$。三段连续接合且非降，故单调，值域在有界集上有界。远处 $A(x)x/|x|=|x|-1\to\infty$，所以强制。恰 $[-1,1]$ 内为零；定理只保证存在，唯一性所需的严格单调在这里失败，因为任意两个不同的区间内点的配对仍为零。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 取 $v=(z+u_*)/2$，则 $z-v=v-u_*=(z-u_*)/2$。由所给下界，
$$
-\epsilon\le\langle f-Av,z-v\rangle
=-\langle Av-Au_*,v-u_*\rangle
\le -m\|v-u_*\|^2=-\tfrac m4\|z-u_*\|^2.
$$
整理得 $\|z-u_*\|\le2\sqrt{\epsilon/m}$。关键是用中点让未知解差和单调配对的方向完全一致，而不是对任意测试点套用同一个估计。

</div>

<div data-mb-solution="ch18-ex06-answer" data-mb-for="ch18-ex06">

**解 18.6。** 取 $v=0$，强单调性给
$$
\langle Au,u\rangle\ge m\|u\|^2 +\langle A(0),u\rangle
\ge m\|u\|^2-\|A(0)\|\,\|u\| .
$$
除以 $\|u\|$ 再让其增大，满足 (18.1)。强单调性蕴含严格单调，故由定理 18.3，任意 $f\in X^*$ 有唯一原像。若 $Au=f,Av=g$，则
$$
m\|u-v\|^2\le \langle f-g,u-v\rangle
\le\|f-g\|\,\|u-v\|.
$$
当 $u=v$ 时所求界直接成立，否则约去 $\|u-v\|$，得到 $\|A^{-1}f-A^{-1}g\|\le m^{-1}\|f-g\|$。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** 弱方程要求 $w'=-x$，故通量 $w(x)=C-x^2/2$。反解导数为 $u'(x)=\operatorname{sgn}(C-x^2/2)|C-x^2/2|^{1/(p-1)}$，由 $u(0)=0$ 积分；另一端为零等价于 $\int_0^1u'(x)\,dx=0$。左端积分作为 $C$ 的函数严格递增，因为点点的反解函数都严格递增；在有限 $C$ 区间用有界支配可证连续。$C=0$ 时积分严格负，$C=1/2$ 时严格正，所以恰有一个 $C$。$p=2$ 时 $u'=C-x^2/2$，零总增量给 $C=1/6$，于是 $u(x)=(x-x^3)/6$。把通量对测试函数分部积分即可核对负载确为 $x$。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** $G_p(c\xi)=\operatorname{sgn}(c)|c|^{p-1}G_p(\xi)$（在零也成立），所以唯一解是 $u_\lambda=\operatorname{sgn}(\lambda)|\lambda|^{1/(p-1)}u$。由于 $f\ne0$，$u$ 不为零。比较负载 $\lambda f$ 与零负载，解差范数为 $|\lambda|^{1/(p-1)}\|u\|_X$，负载差范数为 $|\lambda|\|f\|_{X^*}$。若有指数 $\alpha>1/(p-1)$ 的统一零负载邻域界，把两者的相应幂次相除会得到常数乘 $|\lambda|^{1/(p-1)-\alpha}\to\infty$，矛盾。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 对 $\varphi\in C_c^\infty(\Omega)$ 向盒内零延拓，记横截面坐标为 $x'$、第一轴区间为 $[a,a+D]$。有
$$
|\varphi(x_1,x')|\le\int_a^{a+D}|\partial_1\varphi(t,x')|\,dt
\le D^{1-1/p}\left(\int_a^{a+D}|\partial_1\varphi(t,x')|^p\,dt\right)^{1/p}.
$$
取 $p$ 次幂再对 $x_1$ 积分，增加因子 $D$；再对 $x'$ 积分给 $\|\varphi\|_p^p\le D^p\|\partial_1\varphi\|_p^p$。对 $u\in W_0^{1,p}$ 取这样的光滑函数序列在 $W^{1,p}$ 中收敛，得到所求。这里用的是空间作为紧支撑光滑函数闭包的定义，不需要用光滑边界上的迹来定义零端值。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** $\phi'$ 为两段斜率 $2,-2$，所以 $\int|\phi'|^p=2^p$，而 $\int\phi=1/2$。测试 $\phi$ 得 $2^p|t|^{p-2}t=1/2$，故 $t=2^{-(p+1)/(p-1)}$，正是 $u_h(1/2)$。真解中点为 $(p-1)2^{-p/(p-1)}/p$。$p=2$ 时两者全是 $1/8$；$p=3$ 时离散值是 $1/4$，真值是 $1/(3\sqrt2)<1/4$。单个离散点恰好正确不是 Galerkin 定义所保证的；它保证的是有限维测试条件。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 对 $T>0$，算子沿同一射线满足 $A(Tu_0)=T^{p-1}Au_0$，而 $u-v=u_0$。所以
$$
\langle Au-Av,u-v\rangle
=\big[(T+1)^{p-1}-T^{p-1}\big]\|u_0\|_X^p .
$$
中间差等于 $(p-1)\tau^{p-2}$（$\tau\in(T,T+1)$），当 $T\to\infty$ 趋零；但 $\|u-v\|_X^2=\|u_0\|_X^2>0$ 不变。故不存在这样的共同正 $c$；(19.4) 中对解大小的依赖不是可直接删掉的记号。

</div>

## 第二十章

[返回章末习题](20_brouwer_degree_by_signed_regular_zeros.md#习题)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 可逆性说明 $Ax=0$ 当且仅当 $x=0$，且在此处的导数就是 $A$。它没有边界零点，而且唯一零点正则，所以 $\deg(A,U,0)=\operatorname{sgn}\det A$。只反转一个坐标时，矩阵在该方向的对角元为 $-1$，别的为 $+1$，行列式为 $-1$，度为 $-1$。若有至少两个坐标并反转两个，负号成对出现，行列式为 $+1$，度为 $1$。两个例子的零点个数相同，但局部定向不同。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 选 $0<|y|<1$，则 $z^m=y$ 有 $m$ 个不同的复根，它们都在开盘中。对每个根，复导数为 $m z^{m-1}\ne0$；乘非零复数 $c$ 的实线性行列式为 $|c|^2>0$，故每根贡献一。考虑 $f_t(z)=z^m-ty$，当 $|z|=1$ 时有 $|z^m|=1>|ty|$，所以整个同伦没有边界零点，$f$ 的度等于 $f_1$ 的正则计数，即 $m$。并不是在原点把零行列式误记成一个符号，而是利用目标值的小移动取得合法的正则计算。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 方程有三个零点 $-1,0,1$，导数 $3x^2-1$ 在这些点为 $2,-1,2$。故 $\deg(f,U,0)=1-1+1=1$，而 $V$ 只剩正则零点 $0$，所以 $\deg(f,V,0)=-1$。在 $-1,1$ 附近分别取两个很小、与 $V$ 不交且闭包在 $U$ 中的区间，每个度都是一。切除和可加性给原大区间的度正等于这个 $-1$ 加上两个小区间各自的 $+1$。因此域变动后差值是两个被移出的零点的局部正贡献，不是同伦定理失效。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 对 $t\in[0,1]$ 和 $|x|=R$，有 $|x-tC(x)|\ge R-t|C(x)|>0$，故 $I-tC$ 的度不变。起点是恒等且原点在球内，度为一；所以末端 $I-C$ 有一个开球内零点，即固定点。若边界只要求 $|C(x)|\le R$，取 $C$ 恒等于某个固定向量 $p$，其中 $|p|=R$。它唯一的固定点是 $p$，落在边界而不在开球内。此时 $I-C$ 在边界取零，不满足所用度的定义。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 复平方在开盘的度按练习 20.2 为二。对 $t^3$，取足够小的非零实目标 $y$，其原像是唯一的实立方根 $t=y^{1/3}$，其导数 $3t^2$ 为正；将目标从零移动到 $y$ 不会超过端点的绝对函数值一，因此该一维度为一。两者乘积的度为 $2\cdot1=2$。原来的唯一零点 $(0,0)$ 是退化的；对目标进行小的正则移动后，复坐标上出现两个正向原像，和一条实坐标的原像组成两个局部正贡献。因此退化零点的度不必等于其作为点的数目。

</div>

## 第二十一章

[返回章末习题](21_leray_schauder_degree_by_finite_dimensional_reduction.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 凡 $\lambda\ne1$，开球闭包中唯一的固定点是零，不触及边界；将有限维值域取为 $\mathbb R e$，算子限制为 $s\mapsto(1-\lambda)s$。所以 $\lambda=2$ 时度为 $-1$，而 $\lambda=1/2$ 时度为 $1$。当 $\lambda=1$，直线 $\mathbb R e$ 上的点全固定，该直线与开球边界相交，故边界条件失败，度没有定义。它不是一个可用连续延拓任意指定的临界值。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** $K$ 的像在 $\mathbb R e_1$ 上，且在每个有界球上有界，故紧。固定点必须形如 $s e_1$，方程是 $s=2s-s^3$，即 $s^3-s=0$。所以固定点正是 $-e_1,0,e_1$，在半径二的球内全有，在半径半的球中只有零；两种球的边界均无固定点。用 $K$ 自身作有限维近似，直接落到练习 20.3 的一维度，所以结果分别是 $1$ 与 $-1$。如果在任何包含 $e_1$ 的更高有限维子空间中计算，补方向的方程只是恒等约束，乘积度为一；正是降维引理保证无限空间的计算不需要给额外坐标臆造符号。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 设 $K_N$ 只保留前 $N$ 个对角坐标，则 $\|K-K_N\|=\sup_{j>N}|\lambda_j|\to0$。因此 $K$ 紧：对单位球的像，任意给定尺度上可先用足够接近的有限秩像的有限覆盖来覆盖。由于 $\lambda_j\to0$ 且每个 $\lambda_j\ne1$，有 $a:=\inf_j|1-\lambda_j|>0$；进而 $\|(I-K)x\|\ge a\|x\|$，故边界间隔至少为 $a$。取 $N$ 足够大使误差小于 $a/3$ 且所有 $\lambda_j>1$ 的下标都已包含。有限维度为
$$
\operatorname{sgn}\prod_{j=1}^N(1-\lambda_j)=(-1)^{\#\{j:\lambda_j>1\}}.
$$
对所给序列，只有前两个值大于一，负的 $\lambda_3$ 只使第三因子更大且仍为正，故度为 $+1$。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 在 $t>0$，用 $\ell_t(x)=\langle x,u(t)\rangle$，有 $\ell_t(u(t))=1$；一维限制的因子为 $1-c$。当 $c<1$，每个 $t>0$ 的度是 $+1$，与 $t=0$ 的恒等度相同。当 $c>1$，每个 $t>0$ 的度为 $-1$，而 $t=0$ 为 $+1$，因此确有跳变。当 $c=1$，$u(t)$ 本身落在球面且为固定点，$t>0$ 的度没有定义。若 $c=0$，总像只有一个点，当然紧；若 $c\ne0$，总像含 $K_{1/n}e_n=c e_n$，其任意两项距离为 $\sqrt2|c|$，故不相对紧。$c<1$ 且非零时虽然度恰好没变，仍然没有联合紧性，不能仅凭每一片紧来调用同伦定理。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** $\tanh$ 的绝对值不超过一，导数绝对值也不超过一，因此 $K$ 对上确界范数连续，且每个像的范数不超过三。两个自变量 $r,s\in[0,1]$ 之间，$K(x)$ 的增量满足 $|K(x)(s)-K(x)(r)|\le3|s-r|$，所以像等度连续；Arzelà–Ascoli 定理给相对紧性。对半径四的球，$x=tK(x)$ 在边界不可能，因为右端范数至多三。联合紧同伦把 $I-K$ 的度连到恒等的度一，因而有固定点。该点满足 $x(s)=s+2\int_0^s\tanh(x(t))\,dt$，微积分基本定理给
$$
x'(s)=1+2\tanh(x(s)),\qquad x(0)=0.
$$
反过来对这个初值问题的连续可微解积分即得同一个固定点方程。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**习题 22.1 解。** 线性化为零，值域为零，核为整个一维空间，可取 $\phi=1,\psi(y)=y$。没有补空间变量，所以 $g(\lambda,s)=\lambda s-s^2$，$h(\lambda,s)=\lambda-s$。横截量 $h_\lambda(0,0)=1$，且 $F_{uu}(0,0)=-2$，由 (22.2) 分支斜率为一。直接因式分解 $s(\lambda-s)=0$，也恰给零解和 $\lambda=s$ 两条解线。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**习题 22.2 解。** $L(s,w)=(0,w)$，核由 $(1,0)$ 张成，值域为第二坐标轴。取 $\psi$ 为第一坐标、$P(y_1,y_2)=(0,y_2)$；值域方程给 $W(\lambda,s)=s^2$。代回第一坐标得
$$
 g(\lambda,s)=s(\lambda+s+s^2),\qquad \Lambda(s)=-s-s^2.
$$
$\beta=1$，而 $D^2_{uu}F[(1,0),(1,0)]$ 的第一坐标为 $2$，故 (22.2) 预测 $-1$，与精确分支相同。项 $sw$ 在消去 $w$ 后实际成为三次项，影响曲线弯折，但不影响初始斜率。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**习题 22.3 解。** 对所有小 $\lambda$，$w=0$ 已解 $P F(\lambda,0+w)=0$。值域解在补空间里局部唯一，所以 $W(\lambda,0)=0$，沿 $\lambda$ 微分给 $W_\lambda(0,0)=0$。在原点沿 $s$ 微分，得到 $0=PL(\phi+W_s)=L W_s$，因为 $L\phi=0$、$L W_s\in\operatorname{ran}L$。而 $L|_{X_1}$ 是单射，所以 $W_s(0,0)=0$。最后，若 $s=0$ 的一个小解满足整个方程，也必须解值域方程，故其 $w$ 只能等于已知的 $W(\lambda,0)=0$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**习题 22.4 解。** 加号时，实数上 $\lambda^2+u^2=0$ 当且仅当两者皆零；因而零集只是 $u=0$。减号时 $u(\lambda-u)(\lambda+u)=0$，零集是 $u=0$ 及 $u=\pm\lambda$ 三条直线的并；在 $\lambda\ne0$ 时后两条提供两个非零解。两个方程都满足 $L=0$，且 $\partial_\lambda\partial_uF_\pm(0,0)=0$，故 $\beta=0$。零的横截量不能提供定理中的局部唯一标量图，必须继续看更高项。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**习题 22.5 解。** 横截条件等价于 $D_{\lambda u}F(0,0)[\phi]$ 在商空间 $Y/\operatorname{ran}L$ 中的类不为零，因为 $\ker\psi=\operatorname{ran}L$。将核基底换成 $\tilde\phi=a\phi$，其中 $a\ne0$，只把这个类乘上 $a$。任何两个以同一闭余维一空间作核的非零线性泛函都差一个非零标量因子，因此它们判断同一个元素是否在值域内的结果一致。$y_*$ 只用来选择投影的补方向，不改商类，也不出现在这个条件里。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**习题 23.1 解。** 取 $\phi=1$ 和恒等泛函。$D_{\lambda u}F(0,0)=1,\ D^3_{uuu}F(0,0)=6$，故 $\beta=\gamma=1$，分支 $\lambda=-u^2$ 开向负侧。这也从 $u(\lambda+u^2)=0$ 直接看出：当 $\lambda<0$，两个非零小解为 $\pm\sqrt{-\lambda}$；$\lambda\ge0$ 时没有非零解。两方向对称出现，却不是参数两侧各出现一个。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**习题 23.2 解。** 仍以第一坐标为核，第二坐标为值域，取 $\psi(y_1,y_2)=y_1$。第二式给 $W=-s^2$，所以 $g(\lambda,s)=\lambda s-s^3$，开口 $\lambda=s^2$。另一方面 $W_{ss}(0,0)=(0,-2)$（把补分量嵌入整个二维空间），而第一坐标的混合二阶导数来自 $sw$，故
$$
 \tfrac12\psi D^2_{uu}F[(1,0),(0,-2)]=-1 .
$$
这个数正是 $g$ 的三次系数；原式的三阶导数虽然为零，值域中的二次修正在代回耦合项后还是产生了三次项。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**习题 23.3 解。** 因式分解给 $g_\pm=u(\lambda\pm u^4)$；两式的横截量均为一、三次投影均为零。加号给 $\lambda=-u^4$，只开向负侧；减号给 $\lambda=u^4$，只开向正侧。在允许侧内振幅都是 $|\lambda|^{1/4}$，不是非零三次投影时的平方根尺度。两式长向相反也证明了 $\gamma=0$ 时不能单凭 $\beta$ 判断开口。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**习题 23.4 解。** 写 $\phi=\sin x$、$w=W(\Lambda(s),s)$，投影值域方程给
$$
 Lw=-\Lambda(s)w+P(s\phi+w)^3 .
$$
用补空间的有界逆、$X$ 到 $L^\infty$ 的连续嵌入以及 $X$ 到 $L^2$ 的连续嵌入，得到 $\|w\|_X\le C(|\Lambda(s)|\|w\|_X+(|s|+\|w\|_X)^3)$。在小邻域，利用 $(a+b)^3\le4(a^3+b^3)$ 将右端的线性小系数项及 $\|w\|_X^3$ 吸收，得 $\|w\|_X=O(|s|^3)$。再将方程除以 $s^3$，$\Lambda(s)w/s^3\to0$，乘积项趋于 $P\phi^3$，故 $w/s^3\to (L|_{X_1})^{-1}P\phi^3$ 在 $X$ 中。展开 $\sin^3x=(3\sin x-\sin3x)/4$，投影后只留 $-\sin3x/4$，而 $L\sin3x=-8\sin3x$，所以极限为 $\sin3x/32$。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**习题 23.5 解。** 加入 $\eta u^2$ 不改变线性化，也不改变参数混合导数，所以核仍由 $\phi=\sin x$ 张成而 $\beta=1$。新的二阶项为 $D^2_{uu}F(0,0)[\phi,\phi]=2\eta\phi^2$，故 (22.2) 给
$$
 \Lambda'(0)=-\eta\frac{\int_0^\pi\sin^3x\,dx}{\int_0^\pi\sin^2x\,dx}
 =-\frac{8\eta}{3\pi}.
$$
这里 $\int\sin^3x\,dx=4/3$（积分限为 $0,\pi$），而 $\int\sin^2x\,dx=\pi/2$。斜率不为零，小正振幅和小负振幅给出相反符号的 $\lambda$；它们不再同处参数一侧，也不会一般在同一参数值配成正负两个解。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

$0<\lambda<1$ 时无负因子，$m=0$，度为 $+1$；$1<\lambda<3$ 时前两个取负而最后一个仍为正，$m=2$，度仍为 $+1$；$\lambda>3$ 时三个取负，$m=3$，度为 $-1$。$\lambda=1$ 的交叉重数为二，奇重定理不决定；$\lambda=3$ 对应 $1/3$ 的一重谱点，必有非零解积累到该参数的零解。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

若 $\|K\|>0$，取 $|\lambda-\lambda_*|\le c/(2\|K\|)$ 并留在所考察的正参数区间。由
$$
 \|(I-\lambda K)u\|\ge \|(I-\lambda_*K)u\|-|\lambda-\lambda_*|\|K\|\|u\|
 \ge(c/2)\|u\|.
$$
若 $K=0$，线性下界本就不依赖参数。把参数窗取成紧区间，一致小余项给共同半径，在其中 $\|N(\lambda,u)\|\le(c/4)\|u\|$。故对每个非零 $u$，$\|F_\lambda(u)\|\ge(c/4)\|u\|>0$，这个小球对整个参数窗通用。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

两模型的原点线性化均为 $(1-\lambda)I_2$，在 $\lambda\ne1$ 时行列式为 $(1-\lambda)^2>0$，故两侧度均为 $+1$。旋转模型的方程与 $u$ 取内积给 $(1-\lambda)|u|^2=0$；若 $u\ne0$，必有 $\lambda=1$，但 $|u|^2Ru$ 不能为零，故实际没有非零解。径向模型则归为 $(1-\lambda+|u|^2)u=0$，所以 $\lambda>1$ 时恰有半径 $\sqrt{\lambda-1}$ 的非零圆周，$\lambda\le1$ 时无非零解。两非线性项的模长都为 $|u|^3$，对原点是小余项，而在有限维有界集上连续且有界，在这里像相对紧。故不同现象不是出于破坏假设，而是偶重跨越不能强制变号。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

$\lambda\kappa>1$ 等价于 $j<\lambda$。当 $\lambda=5/2$，合格的是 $j=1,2$，故 $m=2$、度 $+1$。当 $\lambda=7/2$，再添 $j=3$，故 $m=3$、度 $-1$。若只截前两个，第三特征因子 $1-7/6=-1/6$ 被错误替成正的恒等因子；这样的截断不满足命题证明中在正交补上 $\|\lambda K(I-P)\|<1$ 的条件，更不能建立无边界碰撞的线性同伦。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

方程 $u(1-\lambda+u^2)=0$ 的非零解是 $\pm\sqrt{\lambda-1}$，在 $\lambda>1$ 出现并向 $(1,0)$ 积累。换成 $u(1-\lambda-u^2)=0$ 后，非零解变为 $\pm\sqrt{1-\lambda}$，在 $\lambda<1$ 出现。两式的线性化和局部度跨越完全相同，都是一重特征值使度变号。奇重定理保证的「非零解积累在该点」两者都有，而出现侧别由三次项的符号决定。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

整个给定参数范围有 $1-\lambda\ge-3/2$ 且 $1-\lambda/2\ge-3/2$。由 $x^4+y^4\ge(x^2+y^2)^2/2$，球面上的配对至少为 $-\tfrac32R^2+\tfrac12 R^4$，故可统一取 $R=2$。在 $\lambda=3/2$，第一坐标为零或 $\pm1/\sqrt2$，第二坐标只能为零；三个解都在大球内。只有一个线性方向负，零解局部度是 $-1$，球壳度是 $1-(-1)=2$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

此时第一坐标为 $0,\pm\sqrt{3/2}$，第二坐标为 $0,\pm1/2$，共九种组合。对某一坐标，零点处该导数因子为负，而取对应非零值时导数是原负系数的 $-2$ 倍，严格为正。故一个坐标非零另一个为零的四点指数为 $-1$，两个都非零的四点指数为 $+1$。原点两个导数因子都负，局部指数 $+1$；总和 $-4+4+1=1$，与外球度相符。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

设 $\beta=1-\lambda/2>0$。除第一坐标外的线性系数均至少为 $\beta$，第二坐标的四次项非负。所以在球面上
$$
 \langle F_\lambda(u),u\rangle
 \ge u_1^4-\frac{\lambda}{2}u_1^2+\beta R^2
 \ge-\frac{\lambda^2}{16}+\beta R^2 .
$$
选 $R^2>\lambda^2/(16\beta)$ 即朝外。所有 $j\ge3$ 的坐标只有线性项 $1-\lambda/j>0$，故解的这些坐标全零；第二坐标的线性系数正且三次同号，也只能为零。第一坐标为 $0,\pm\sqrt{\lambda-1}$，所以解与二维模型完全相同。无限维尾部只是保留正方向，不进入非零根，也不添符号。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

共同外半径可取二，因为 $\langle F_\lambda(u),u\rangle=u^4+(1-\lambda)u^2\ge16-4>0$ 当 $|u|=2$ 且 $\lambda\le2$。零解的导数 $1-\lambda<0$，所以每个参数的球壳均有非零解。然而所有非零解恰是 $\pm\sqrt{\lambda-1}$，当 $\lambda\downarrow1$ 时范数趋于零。给定任一正下界 $d$，取 $1<\lambda<\min\{2,1+d^2\}$ 即违反该界。这不矛盾，因为局部排除非零解的小球半径依赖参数。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

在靠近 $+1$ 的小区间里，除零点外函数为正，两个区间端点同号为正；守住这两个端点，直线同伦到一个恒正函数不经过边界零点，故局部度为零。同理靠近 $-1$ 的小区间两端都负，也有度零。原点处导数为一、局部度 $+1$，外围总度仍为一。两个非零零点的导数都是零，穿过时不变号；所以它们并非两个非退化指数的 $+1$ 或 $-1$，而是两个局部度为零的退化零点。

</div>


## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** 单调性给下界。若 $d>\max(\alpha(A),\alpha(B))$，两集合各能用有限个直径至多 $d$ 的块覆盖，合并两族便覆盖 $A\cup B$。令 $d$ 下降到右边，得等式。对可数并，在 $\ell^2$ 里取紧单点集 $\{e_j\}$，各自的刻度均为零；它们的并中不同向量距离为 $\sqrt2$，直径小于 $\sqrt2$ 的块至多装一个，故非紧性为 $\sqrt2$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** 由和集不等式 $\alpha(A+K)\le\alpha(A)+\alpha(K)=\alpha(A)$。固定 $k\in K$ 得 $A+k\subset A+K$，用平移不变性给反向不等式。对第二问，设 $E=\{a_j:j\ge1\}$、$G=\{a_j+r_j:j\ge1\}$、$R=\{r_j:j\ge1\}$。残差序列收敛到零，$\overline R$ 紧。虽然加法只沿同一指标，仍有 $G\subset E+R$ 及 $E\subset G-R$，两个方向各用一次和集不等式便得等式。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** 平均点 $m^{-1}\sum_{j=1}^m e_j$ 在凸包内，范数 $m^{-1/2}\to0$，故 $0\in D$。但 $\{e_j\}$ 已不全有界，包含它的 $D$ 不紧，且由 (26.3) 有 $\alpha(D)=\sqrt2$。对球半径刻度，$D$ 在闭单位球内，因为单位球闭凸且包含 $A$；任意半径大于一的球可单独覆盖。另一方面，$\chi(D)\ge\chi(A)=1$，故 $\chi(D)=1$。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** 若 $x_j=k_j+u_j\to x$，其中 $k_j\in K$、$\|u_j\|\le1/n$，取子列使 $k_j\to k\in K$，则相同子列的 $u_j\to x-k$ 仍在闭球，证明 $D_n$ 闭。由第 26.2 题的和集等式，$\alpha(D_n)=\alpha(\overline B(0,1/n))\le2/n$。每个 $x\in D_n$ 与构成它的 $k\in K$ 相距至多 $1/n$，故若 $x$ 属于所有 $D_n$，则 $d(x,K)=0$，闭性给 $x\in K$；反向包含显然。取 $X=\ell^2$、$K=[0,e_1]$，每个 $D_n$ 都包含 $\{e_j/n:j\ge1\}$，点间距为 $\sqrt2/n$，故每一层都不紧，交集却是一条线段。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** 单位球面与有限个坐标泛函的零空间均闭，故每个 $C_n$ 闭；范数恒一保证有界，$e_n\in C_n$ 保证非空。每升一个指标只是多令一个坐标为零，故递减。公共点的所有坐标都为零，与范数为一矛盾。每个 $C_n$ 包含整个 $\{e_j:j\ge n\}$，不同向量相距 $\sqrt2$，故 $\alpha(C_n)\ge\sqrt2$，绝不趋零。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1** $\|T(x)\|\le a+b\le1$；右移是等距，所以 $aU$ 的 Lipschitz 常数为 $a$，常值平移的像紧。推论 27.2 得到 $q=a$ 可行。固定点逐坐标满足 $x_1=b$ 及 $x_j=ax_{j-1}$，因此唯一候选是 $x=(b,ab,a^2b,\ldots)$。其范数为 $b/\sqrt{1-a^2}\le(1-a)/\sqrt{1-a^2}\le1$，而递推保证它确为解。$T(e_j)=ae_{j+1}+be_1$ 两两相距 $a\sqrt2$，故像不相对紧。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2** 推论已给 $q=1/2$。反向取 $A=\{e_j:j\ge2\}$；$\alpha(A)=\sqrt2$，且 $T(A)=\{e_{j+1}/2:j\ge2\}$ 的 $\alpha$ 为 $\sqrt2/2$，所以任何统一常数均不小于 $1/2$。选 (27.2) 的两个真解 $u=0$ 和 $v=(1/2,1/4,\ldots)$，令序列在它们之间交替。残差恒零，聚点恰为这两个真解，距解集恒零；定理没有在可能多解时宣称序列只能有一个极限。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3** 由 $|\sin|\le1$，$\|Tf\|_\infty\le1$。积分部分的所有函数绝对值至多 $1/2$、Lipschitz 常数至多 $1/2$，故由 Arzelà–Ascoli 相对紧；它关于 $f$ 连续，因为 $\sin(4u)$ 的 Lipschitz 常数至多四。线性部分的常数为 $1/2$，所以 (27.1) 成立。比较常函数 $f(t)=u>0$ 与零函数，在 $t=1$ 处输出差为 $u/2+\sin(4u)/2$，除以 $u$ 后趋于 $5/2>1$；故不逐点压缩。不动点方程化为 $f(t)=\int_0^t\sin(4f(s))\,ds$，因此 $f'(t)=\sin(4f(t)),\ f(0)=0$。右端是全局 Lipschitz，初值解唯一，零函数满足方程，故不动点正是零。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4** 若下确界为零，则能在远集中选取 $x_n$ 使 $\|x_n-Tx_n\|<1/n$。定理 27.3 给 $d(x_n,F)\to0$，与固定下界 $\varepsilon$ 矛盾。若 $Yy=y$，则 $\|y-Ty\|=\|Yy-Ty\|\le\sup_C\|Y-T\|$。在给定的严格阈值下，这个残差不可能来自远集中的点，所以 $d(y,F)<\varepsilon$。这里不需要 $Y$ 也满足 Darbo 的条件，只需要这个不动点已经存在。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5** 对任意 $z\in\ell^2$，先截断为前 $k$ 个坐标的向量 $z^{[k]}$。固定 $k$ 时，$\langle x^{(N)},z^{[k]}\rangle$ 随 $N\to\infty$ 趋零，而
$$
 |\langle x^{(N)},z-z^{[k]}\rangle|\le\|z-z^{[k]}\|\longrightarrow0
 \quad(k\to\infty)
$$
对 $N$ 一致成立，得弱收敛。对 $M<N$，内积为 $\sqrt{M/N}$，所以距离为 $\sqrt{2-2\sqrt{M/N}}$。固定截面 $\operatorname{span}(e_1,\ldots,e_k)$ 中，$Ue_k=e_{k+1}$ 出了截面；要得到截面自映射还需投影或另改最后一坐标，那已不是原映射。

</div>

## 第二十八章　渐近中心与有界轨道

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1** 对 $x=(u,v)$，两个子列重复出现，故 $r(x)=\max(|u+1|,|u-1|,|v|)=\max(1+|u|,|v|)$。最小值为一；取到它要求 $u=0$ 且 $|v|\le1$。故渐近中心是一整段竖直线，不是唯一点。这个范数不是一致凸范数，所以与定理 28.1 无矛盾。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2** 取两项平方距离的最大值得
$$
 r(x)^2=\|a\|^2+\|x\|^2+2|\langle a,x\rangle|.
$$
故中心唯一为零，半径 $\|a\|$。去掉最后一项后恰留下 $r(0)^2+\|x-0\|^2$，所以 (28.2) 成立；当 $x\perp a$ 时达到等号。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3** 对 $z_0\ne0$，有 $z_j=(-1)^jz_0$；用上题得到中心零且最小半径 $\|z_0\|$。相邻两项互为负号，故 $\|z_{j+1}-z_j\|=2\|z_0\|$，始终不为零。找到固定中心的证明不要求原映射的未经平均迭代自行安静下来。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4** 轨道为 $e_1,e_2,\ldots$，不同项间距 $\sqrt2$，所以没有 Cauchy 子列，也没有强收敛子列。对任意 $x=(x_j)\in\ell^2$，有 $x_j\to0$，从
$$
 \|e_j-x\|^2=1+\|x\|^2-2\operatorname{Re}x_j
$$
得到 $r(x)^2=1+\|x\|^2$（实空间去掉实部记号）。故最小半径一且只有 $x=0$ 取到。这条有界轨道本身弱趋零，但半径公式并不需要先使用弱收敛定理。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5** 逐项相减并取上极限，得两套半径函数满足 $|r(x)-r'(x)|\le\varepsilon$。于是
$$
 r(c')\le r'(c')+\varepsilon
        \le r'(c)+\varepsilon\le r_*+2\varepsilon.
$$
由 (28.2)，$\|c'-c\|^2\le r(c')^2-r_*^2\le(r_*+2\varepsilon)^2-r_*^2=4r_*\varepsilon+4\varepsilon^2$。再取平方根得所需结论。

</div>

## 第二十九章　渐近非扩张与共同不动点

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1** 若取 $(0,1)$ 与 $(0,0)$，输入距离一、输出距离二，所以并非非扩张；而任意两点的输出距离至多两倍输入距离，故可取 $k_1=2$。$T^2$ 恒为零，其后仍为零，故对 $n\ge2$ 取 $k_n=1$。固定点必须满足 $y=0$、$x=2y=0$，所以只有原点。每条轨道第二步以后都到原点，删去有限前缀不改变半径函数，中心为原点、半径零。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2** 由第二条 (29.3)，
$$
 \|T^n c-c\|\le
 \sqrt{2r_*d/(n+1)^2+d^2/(n+1)^4}
 \le \frac{\sqrt{2r_*d+d^2}}{n+1}.
$$
这控制的是从渐近中心出发的长次幂；确定 $Tc=c$ 后，该中心的轨道其实恒定。上界的用途是证明这一点，不是为原来用于定义中心的轨道给出收敛速率。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3** 令 $T(x)=-1$、$S(x)=1$。它们都把任意两点距离变成零，故非扩张；各自固定集合分别是 $\{-1\}$ 和 $\{1\}$，交集空。$TS(x)=-1$、$ST(x)=1$，故不交换。这里若先将范围限制到某一个的固定集合，另一个就把它整个送出，被破坏的正是共同固定点证明中的不变性。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4** 每个 $Ux$ 都在 $C$ 内，故它们的平均 $c$ 属于 $C$。对任意 $V\in G$，左乘 $U\mapsto VU$ 是 $G$ 的双射，故
$$
 Vc=\frac1{|G|}\sum_{U\in G}VUx
      =\frac1{|G|}\sum_{U\in G}Ux=c.
$$
不要求交换，因为用的是有限群的乘积封闭与乘法重排。一般的有限非扩张映射族既未必组成群，也未必保持平均，所以并不能用这份更短的证明。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5** 因 $C_k\subset C_j$ 对 $k\ge j$，$x_k\in C_j$。投影不等式 $\operatorname{Re}\langle 0-x_j,x_k-x_j\rangle\le0$ 给 $\|x_k-x_j\|^2\le\|x_k\|^2-\|x_j\|^2$。平方范数右端由单调有界数列的差给出，故 $(x_j)$ 是 Cauchy。每个固定的 $C_i$ 包含后续所有 $x_j$，闭性给极限 $x$ 在其内。对任何 $y\in\bigcap_j C_j$ 都有 $\|x_j\|\le\|y\|$，取极限得 $\|x\|\le\|y\|$。故 $x$ 是整个交集的最小范数点，由 Hilbert 投影唯一性也是唯一的。

</div>

## 第三十章

[返回第三十章习题](30_nonlinear_cesaro_means_and_uniform_shift_limits.md#习题)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解。** $x_j=(-1)^jx_0$。$N$ 为偶数时在窗口中两两抵消，$y_{N,k}=0$、残差为零。$N$ 为奇数时剩下首项的符号，
$$
         y_{N,k}=\frac{(-1)^k}{N}x_0,\qquad
         \|Ty_{N,k}-y_{N,k}\|=\frac{2}{N}\|x_0\|.
$$
所以所有移动窗口都在范数中平均到零，而 $x_0\ne0$ 时原轨道在 $x_0,-x_0$ 之间来回，不收敛。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解。** 用 $x_j-p$ 替换每项，不改变两平均之差。若 $\ell\le N$，两窗口中的 $N-\ell$ 个公有项抵消，只剩两端各 $\ell$ 项，每项范数至多 $R$，故上界是 $2R\ell/N$。若 $\ell>N$，直接以两均值到 $p$ 的距离各至多 $R$，得上界 $2R$。当 $\ell$ 随 $N$ 一起长到与 $N$ 同阶或更大时，这个界不再趋零。故定理 30.2 要对任意窗口另证明残差一致趋零，并用标量平均辨认极限。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解。** 设索引从零开始。任意窗口里小于 $M$ 的索引最多 $\min(M,N)$ 个，这些项每项误差至多 $B$，其余每项至多 $\epsilon$，所以
$$
     \left|\frac1N\sum_{j=k}^{k+N-1}a_j-a\right|
          \le B\min(M,N)/N+\epsilon .
$$
给定误差要求，先由原序列收敛固定一个足够小的 $\epsilon$ 和相应的 $M$，再令 $N$ 足够大；这个上界不依赖 $k$，从而得到起点一致性。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解。** 首项为 $-b$，其余均为 $b$，故 $y_{N,0}=b(N-2)/N$，$Qx_0=b$。固定集为 $[0,\infty)$；$x_0=-b$ 到其中一点 $q$ 的距离是 $b+q$，所以唯一最近点是 $q=0$，距离 $b$。选择 $Qx_0=b$ 的距离却是 $2b$。均值学习的是原轨道长时间停留在哪里，不是另行最小化到出发点的距离。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解。** 由线性、$Tp=p$ 和初值表示，
$$
 T^j x_0=p+T^jv-T^{j+1}v,\qquad
 y_{N,k}-p=\frac{T^k v-T^{k+N} v}{N}.
$$
每个幂的算子范数至多一，故右侧范数不超过 $2\|v\|/N$，与窗口起点无关。这里用的是 $x_0-p$ 在 $I-T$ 的实际像中，有一个有限范数的原像 $v$；仅知道它在像的闭包中，并不能用某个固定 $v$ 获得这个明确系数。

</div>

## 第三十一章

[返回第三十一章习题](31_stable_ergodic_means_for_almost_orbits_and_semigroups.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解。** 直接代入可核对
$$
    u_n=(-1)^n(u_0-1/3)+(1/3)2^{-n}.
$$
因为 $e_n=2^{-n-1}$，从第 $m$ 步起的误差尾和为 $2^{-m}$，由引理 31.1 得 $\eta_m\le2^{-m}$。对显式解平均，交替项和的绝对值至多一倍系数 $|u_0-1/3|$，几何项和至多 $2/3$，再除以 $N$，于是平均趋于零。除非交替系数消失，否则这是均值收敛而非原序列收敛。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解。** $|u_n|\le1$，且
$$
 |u_{n+1}-u_n|\le|\log(n+2)-\log(n+1)|\le1/(n+1).
$$
记 $f(x)=\sin(\log x)$，则 $|f'(x)|\le1/x$。在各单位区间比较左端和积分，误差总量至多 $1+\sum_{j=1}^{N-1}1/j=O(\log N)$。而
$$
  \int_1^N f(x)\,dx
             =\tfrac12 N(\sin\log N-\cos\log N)+\tfrac12 .
$$
所以窗口从头平均是 $\tfrac12(\sin\log N-\cos\log N)+O((1+\log N)/N)$。取 $N$ 接近 $e^{2\pi k+3\pi/4}$ 和 $e^{2\pi k+7\pi/4}$ 的两个整数子列，两主项分别趋于 $\sqrt{2}/2$ 和 $-\sqrt{2}/2$；取整造成的对数误差趋零。故平均没有极限，本地残差小且有界仍不够。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解。** 直接积分得
$$
        Y_L=\frac{e^{iL}-1}{iL}x,\qquad
        \|Y_L\|\le 2\|x\|/L .
$$
因 $S(s)Y_L-Y_L=(e^{is}-1)Y_L$，所以残差精确等于 $2|\sin(s/2)|\,\|Y_L\|$，当 $Y_L=0$ 时两边也同为零。这里线性与旋转的代数结构给出了比通用方差上界更快的 $1/L$ 衰减。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解。** 若要求对所有 $t$ 固定，则第二坐标必须为零，共同固定集是 $\{(a,0):a\in\mathbb R\}$。轨道均值为 $(a,b(1-e^{-L})/L)$，故趋向 $(a,0)$，误差范数至多 $|b|/L$。第一坐标原样保留；平均收敛到固定集内一点和“所有轨道都受到指向原点的收缩”是两回事。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解。** 令 $d(t)=\|u(t)-S(t)x\|\to0$。由半群与非扩张，
$$
 \|u(t+r)-S(r)u(t)\|
     \le d(t+r)+\|S(r)S(t)x-S(r)u(t)\|
     \le d(t+r)+d(t).
$$
对 $r$ 取上确界，右侧趋零。两条时间均值的范数差至多 $L^{-1}\int_0^L d(t)\,dt$；$d$ 连续，开头任一固定时间段的积分有限，余下部分一致地小，故这个平均趋零。准确轨道均值的弱极限由定理 31.4 已知，从而两者具有同一个弱极限。

</div>
