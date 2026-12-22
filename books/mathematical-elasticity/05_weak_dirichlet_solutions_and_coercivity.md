# 第五章　给定边界位移时，弱解为什么存在

实际给定的体力不一定平滑，材料也可能在一条内部界面上突然换掉。如果要求位移处处二次可导，再逐点检查平衡方程，就可能在界面附近提出了比模型更强的要求。第三章的分部积分提供了另一条路：让每个允许的试探位移记一笔功，只要求所有这些功都平衡。

这也补上了上一章未回答的问题。应变控制住试探位移的大小以后，能量的下确界是否真的由某个位移达到？在全位移边界下，可以直接从二次能量中读出极小化序列的 Cauchy 性，不必先假定任何平滑解存在。

## 5.1　载荷在试探空间上做功

设 $\Omega\subset\mathbb R^d$ 为非空有界开集，$d\ge2$。取上一章的空间
$$
V=H_0^1(\Omega;\mathbb R^d),\qquad \|v\|_V=\|\nabla v\|_2.
$$
按 (4.2)，这是与 $H^1$ 范数等价的 Hilbert 范数；完备性也因此保留。边界位移用一个已给定的延拓 $g\in H^1(\Omega;\mathbb R^d)$ 表示，可容许位移为 $g+V$。即使边界不光滑，这仍是明确的定义：两个延拓相差 $V$ 中的元素，就指定同一个可容许类。这里没有假定每份形式上写下的边界数据都有 $H^1$ 延拓。

记 $\operatorname{Sym}_d$ 为实对称 $d\times d$ 矩阵空间，$E:H$ 是 Frobenius 内积。设 $\mathbb C(x)$ 是作用在 $\operatorname{Sym}_d$ 上的线性映射，对 $x$ 可测，且几乎处处自伴，满足同一个有穷常数 $M$ 给出的界 $|\mathbb C(x)E|\le M|E|$。材料无需空间均匀。记
$$
a(u,v)=\int_\Omega \mathbb C(x)e(u):e(v)\,dx.
\tag{5.1}
$$
对 $H^1$ 位移，该积分有意义且 $a(u,v)=a(v,u)$；Cauchy–Schwarz 给出 $|a(u,v)|\le M\|e(u)\|_2\|e(v)\|_2$。

**定义 5.1（固定位移边界的弱平衡）。** 给定 $V$ 上的连续线性泛函 $\ell$ 作为载荷。若 $u\in g+V$ 满足
$$
a(u,v)=\ell(v)\qquad(v\in V),
\tag{5.2}
$$
就称 $u$ 为弱解。$a(u,v)$ 是内力在试探位移 $v$ 上的功，$\ell(v)$ 是相应的外力功。这样的定义不要求弱解有二阶弱导数。

例如，若 $f\in L^2(\Omega;\mathbb R^d)$、$S\in L^2(\Omega;\operatorname{Sym}_d)$，可取 $\ell(v)=\int_\Omega (f\cdot v+S:e(v))\,dx$。由 (4.2) 和 $\|e(v)\|_2\le\|v\|_V$，
$$
|\ell(v)|\le\bigl((L/2)\|f\|_2+\|S\|_2\bigr)\|v\|_V
$$
（$L$ 是任一坐标带宽）。若这时应力 $\sigma[u]=\mathbb C e(u)$，代紧支集光滑 $v$ 并用两个矩阵的对称性，可由 (5.2) 得到
$$
-\operatorname{div}(\sigma[u]-S)=f
\quad\text{在分布意义下}.
\tag{5.3}
$$
矩阵的散度仍按行取。反过来，若 $u\in g+V$ 满足 (5.3)，分布等式先给出紧支集光滑测试的平衡，再由两边对 $V$ 连续和密度得到 (5.2)。在光滑常系数、$S=0$ 时，这回到第三章的体内平衡，而固定位移的边界处没有再指定牵引。

## 5.2　极小化序列怎样收敛

**定理 5.2（强制性给出唯一弱解）。** 在定义 5.1 的条件下，假设存在常数 $c_0>0$，使
$$
a(v,v)\ge c_0\|v\|_V^2
\qquad\text{对所有 }v\in V.
\tag{5.4}
$$
则有且仅有一个弱解 $u=g+w$，其中 $w\in V$，并且
$$
\|w\|_V\le c_0^{-1}\|\ell-a(g,\cdot)\|_{V^*}.
\tag{5.5}
$$
这里 $V^*$ 是 $V$ 的连续线性泛函空间，范数为单位球上绝对值的上确界。若材料满足几乎处处、所有对称 $E$ 上的共同下界 $\mathbb C(x)E:E\ge m|E|^2$，其中 $m>0$，则可在 (5.4) 取 $c_0=m/2$。

**证明。** 最后一条来自 $a(v,v)\ge m\|e(v)\|_2^2$ 与 (4.1)。记 $\ell_g(v)=\ell(v)-a(g,v)$，这是 $V$ 上的连续线性泛函。令
$$
J_g(v)=\tfrac12 a(v,v)-\ell_g(v)\qquad(v\in V).
$$
由 (5.4)，$J_g(v)\ge(c_0/2)\|v\|_V^2-\|\ell_g\|_{V^*}\|v\|_V$，所以其下确界 $\alpha$ 有限。给定极小化序列 $v_n$，即 $J_g(v_n)\to\alpha$，对任意 $v,w\in V$ 展开对称二次式得
$$
\frac{J_g(v)+J_g(w)}{2}-J_g((v+w)/2)
=\frac18 a(v-w,v-w).
$$
用 $v=v_n,w=v_k$，中点能量至少为 $\alpha$。因而 $c_0\|v_n-v_k\|_V^2/8$ 由两个能量到下确界的平均差控制，随 $n,k$ 同时趋于无穷而趋于零。由完备性 $v_n\to w_*$，由连续性 $J_g(w_*)=\alpha$。

对任意 $v\in V$，实变量函数 $s\mapsto J_g(w_*+sv)$ 在 $s=0$ 取最小值。展开一次项得到 $a(w_*,v)=\ell_g(v)$，等价于 $u=g+w_*$ 满足 (5.2)。若有另一解，二者之差在 $V$ 中，且用该差作测试会得到它的 $a$ 能量为零；由 (5.4) 差为零。最后取 $v=w_*$，应用连续泛函的范数上界；$w_*=0$ 时估计显然，否则约去一份 $\|w_*\|_V$ 得 (5.5)。

同样的测试还能估计数据变化：保持 $a$ 与可容许类不变，若两个载荷分别为 $\ell_1,\ell_2$，相应弱解满足 $\|u_1-u_2\|_V\le c_0^{-1}\|\ell_1-\ell_2\|_{V^*}$。这是对两式相减后用解差测试的结果，而不是要求重新获得两份经典解。

## 5.3　用一个球内的位移核对力的符号

**例 5.3（球内的常体力，球面全夹紧）。** 取 $\Omega=B_1(0)\subset\mathbb R^3$，$g=0$，没有 $S$ 载荷。采用各向同性常材料 $\mathbb C E=2\mu E+\lambda(\operatorname{tr}E)I$，令 $\mu=2$、$\lambda=-1$。由于 $\mu>0$ 且 $3\lambda+2\mu=1>0$，它在对称应变上严格正定。现在取任意常向量 $b$，考察 $u(x)=(1-|x|^2)b$。把 $u$ 乘上在 $1-|x|^2\le\varepsilon$ 时为零、在 $1-|x|^2\ge2\varepsilon$ 时为一的平滑截断，切掉的部分只占边界的窄壳。该窄壳上 $|u|\le2\varepsilon|b|$，截断导数至多为常数乘 $\varepsilon^{-1}$，所以 $H^1$ 差随壳体积趋于零。故 $u\in V$。

逐项求导得 $\Delta u=-6b$、$\nabla\operatorname{div}u=-2b$。按第三章的应力散度公式，$-\operatorname{div}\sigma[u]=-\mu\Delta u-(\lambda+\mu)\nabla\operatorname{div}u=14b$。所以对体力 $f=14b$，这个 $u$ 确是弱解，也是定理 5.2 给出的唯一位移。用 $v=u$ 测试，得到
$$
a(u,u)=14|b|^2\int_{B_1}(1-|x|^2)\,dx=\frac{28}{5}|B_1||b|^2.
$$
最后一步可把 $1-|x|^2$ 写成对高度 $s\in[0,1]$ 的层积分：高于 $s$ 的区域体积为 $(1-s)^{3/2}|B_1|$。能量是正的，也核对了体力不能取反号。

## 5.4　常系数下，点点正定与整体强制性不是同一个条件

材料逐点正定足以给出 (5.4)，但对常系数、全位移边界，这不是必需条件：不是每个矩阵场都能作为零边界位移的对称梯度。在这一特殊情形，可以直接找出确切的常数。

**定理 5.4（常 Lamé 系数的全位移边界判据）。** 设 $d\ge2$，$\Omega$ 是非空有界开集。对常数 $\lambda,\mu\in\mathbb R$，令 $\mathbb C E=2\mu E+\lambda(\operatorname{tr}E)I$。在 $V$ 上 (5.4) 成立当且仅当
$$
\mu>0,\qquad \lambda+2\mu>0 .
\tag{5.6}
$$
并且 $a(v,v)/\|\nabla v\|_2^2$（$v\in V$，$v\ne0$）的最小值为 $\min\{\mu,\lambda+2\mu\}$，即使该值非正也成立。

**证明。** 由 $\operatorname{tr}e(v)=\operatorname{div}v$ 和 (4.1)，
$$
\begin{aligned}
a(v,v)
&=2\mu\|e(v)\|_2^2+\lambda\|\operatorname{div}v\|_2^2\\
&=\mu\bigl(\|\nabla v\|_2^2-\|\operatorname{div}v\|_2^2\bigr)
 +(\lambda+2\mu)\|\operatorname{div}v\|_2^2 .
\end{aligned}
\tag{5.7}
$$
第二行是把两项非负的量乘上不同系数再相加；这两项未加权时恰好加成 $\|\nabla v\|_2^2$。所以系数的较小者就是一个下界。定理 4.2 构造的紧支集散度为零的非零位移给出比值 $\mu$。另外在 $\Omega$ 内取非零紧支集光滑函数 $\psi$ 并令 $v=\nabla\psi$；$v$ 与梯度都不恒为零，因为零延拓后非零仿射函数不能有紧支集。$\nabla v$ 是对称矩阵场，故 (4.1) 第二个等式给出 $\|\operatorname{div}v\|_2^2=\|\nabla v\|_2^2$，此时比值为 $\lambda+2\mu$。下界即被其中一种位移达到，于是也给出了 (5.4) 的充要条件。

例如 $d=3$、$\mu=1$、$\lambda=-1$ 时，对称应变 $E=I$ 满足 $\mathbb C E:E=-3<0$；但所有 $v\in V$ 都有 $a(v,v)=\|\nabla v\|_2^2$。仿射位移 $u(x)=x$ 不是 $V$ 的成员，因为若在 $V$，(4.1) 将要求 $\|\operatorname{div}u\|_2^2\le\|\nabla u\|_2^2$，即 $9|\Omega|\le3|\Omega|$。因此这个结论不把负的局部能量说成正，也不把控制零边界差分误写成控制所有自由位移。常系数假设同样不可随意删掉：若弹性系数在积分内变化，不能直接拿常权的 Korn 等式去替换加权交叉项。

## 习题

<div data-mb-exercise="ch05-ex01">

**练习 5.1（圆盘内的能量最小值）。** 取二维单位圆盘、全位移零边界、无 $S$ 载荷，令 $\mu=1$、$\lambda=0$、$f=6\mathbf e_1$，其中 $\mathbf e_1$ 是第一坐标基向量。用一个二次多项式求出弱解，并求 $a(u,u)$ 和 $J_0(u)$。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（应力载荷不是直接加到位移上）。** 对有界开集的 $V$，证明任意常对称矩阵 $S_0$ 给出的 $\ell(v)=\int_\Omega S_0:e(v)$ 恒为零。在三维改取 $S(x)=\operatorname{diag}(x_1,0,0)$，求等效体力，并在例 5.3 的材料和球域中给出唯一弱解。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（同一边界可以有两个延拓）。** 设材料 $\mathbb C$ 常值并在 $V$ 上满足 (5.4)，体力与应力载荷均为零。给定仿射延拓 $g(x)=Bx+b$，证明 $u=g$ 是唯一弱解。若换为 $g^\sharp=g+w_0$，其中 $w_0\in V$，求以新延拓表示的修正，并解释真正的位移是否改变。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（材料变了，位移能差多少）。** 令 $\mathbb C,\widetilde{\mathbb C}$ 满足同一个均匀正定下界 $m>0$，且几乎处处 $|(\mathbb C-\widetilde{\mathbb C})E|\le\varepsilon|E|$，$\varepsilon\ge0$。在相同的载荷和可容许类中，两弱解分别为 $u,\widetilde u$。不给材料的导数加假设，证明 $\|e(\widetilde u-u)\|_2\le(\varepsilon/m)\|e(u)\|_2$，并给出全梯度的界。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（达到临界系数后的两种失败）。** 令 $\mu>0$、$\lambda=-2\mu$，$g=0$，并取 $\psi\in C_c^\infty(\Omega)$ 且 $\nabla\psi$ 不恒为零。证明 $a(\nabla\psi,v)=0$ 对所有 $v\in V$ 成立。分别判断零载荷和体力 $f=\nabla\psi$ 时的存在性与唯一性。如果改成 $\lambda<-2\mu$ 且无载荷，能量沿同一个梯度方向会怎样？

</div>

[查看本章题解](SOLUTIONS.md)
