# 第五章　前向一步，后向一步

想在直线 $x_2=0$ 上最小化 $\frac12(x_1+x_2-2)^2+x_2$，可以先沿负梯度走，再把走出直线的部分投回去。即使已经站在最低点 $(2,0)$，梯度仍为 $(0,1)$；负梯度会把点带离直线，投影则恰好抵消这段移动。决定何时停止的不是“梯度为零”，而是“两步合起来不再移动”。

本章把这个想法用在 $0\in A(x)+B(x)$ 上。$B$ 的值取在旧点，因此能直接计算；$A$ 的值取在新点，由第四章的预解算子决定。本章要找出允许的步长，并说明整个序列会收敛到哪里。

## 5.1 显式那步需要什么条件

以下设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 极大单调，$B:H\to H$ 为单值映射。记 $A(x)+B(x)=\{a+B(x):a\in A(x)\}$；若 $A(x)=\varnothing$，这个集合也是空集。

**定义 5.1（余强单调）。** 给定 $\beta>0$，若对一切 $x,y\in H$，
$$
\langle Bx-By,x-y\rangle\ge\beta\|Bx-By\|^2,
$$
就称 $B$ 为 $\beta$-余强单调（cocoercive）。它当然单调；当 $Bx\ne By$ 时，结合 Cauchy–Schwarz 不等式并除以 $\|Bx-By\|$，可得 $\|Bx-By\|\le\|x-y\|/\beta$；当 $Bx=By$ 时同样成立。

普通的单调性与 Lipschitz 性不能代替这一条件。例如第一章的纯旋转 $B(u,v)=(-v,u)$ 满足 $\langle Bx-By,x-y\rangle=0$，却保持向量长度。因此它不是余强单调的，而且显式一步 $x\mapsto x-\gamma Bx$ 会把到原点的距离放大为原来的 $\sqrt{1+\gamma^2}$ 倍。

**引理 5.2（光滑凸函数的梯度）。** 若 $f:H\to\mathbb R$ 凸且处处 Fréchet 可微，梯度 $\nabla f$ 是 $L$-Lipschitz 的，其中 $L>0$，则 $\nabla f$ 为 $1/L$-余强单调。

**证明。** 设 $d=v-u$。沿线段积分导数，利用梯度的 Lipschitz 界，得到
$$
f(v)-f(u)-\langle\nabla f(u),d\rangle
=\int_0^1\left\langle\nabla f(u+td)-\nabla f(u),\,d\right\rangle\,dt
\le \tfrac L2\|d\|^2.
$$
固定 $y\in H$，令 $h(u)=f(u)-\langle\nabla f(y),u\rangle$。凸性给出 $f(u)\ge f(y)+\langle\nabla f(y),u-y\rangle$：把凸性用在 $y+t(u-y)$ 处、除以 $t$，再令 $t\downarrow0$ 即得。因此 $h$ 在 $y$ 取到最小值。$h$ 的梯度仍是 $L$-Lipschitz 的，在上式取 $u=x$、$v=x-\nabla h(x)/L$ 并用于 $h$，得
$$
h(y)\le h(x-\nabla h(x)/L)\le h(x)-\frac{\|\nabla h(x)\|^2}{2L}.
$$
把 $h$ 写回 $f$，交换 $x,y$ 再推一次，两式相加即得 $\langle\nabla f(x)-\nabla f(y),x-y\rangle\ge\|\nabla f(x)-\nabla f(y)\|^2/L$。

## 5.2 两步合在一起的距离估计

先从旧点 $x$ 做前向更新 $Fx=x-\gamma Bx$，再做后向更新 $Tx=J_{\gamma A}(Fx)$，其中 $\gamma>0$。由定理 4.3，$Tx$ 对每个 $x\in H$ 都有唯一的值。由预解算子关系，
$$
Tx=x
\quad\Longleftrightarrow\quad
-\!Bx\in A(x)
\quad\Longleftrightarrow\quad
0\in A(x)+B(x).
$$
两个映射都不需要分别在解上不动。

**命题 5.3（一步平方估计）。** 若 $B$ 为 $\beta$-余强单调，且 $0<\gamma<2\beta$，令
$$
F=I-\gamma B,\qquad T=J_{\gamma A}F,\qquad
a=\frac{2\beta-\gamma}{\gamma},\qquad c=\frac{a}{1+a}=1-\frac{\gamma}{2\beta}.
$$
那么，对任意 $x,y\in H$，若记 $u=(I-F)x-(I-F)y$、$v=(F-T)x-(F-T)y$，有
$$
\|Tx-Ty\|^2+a\|u\|^2+\|v\|^2\le\|x-y\|^2. \tag{5.1}
$$
并且
$$
\|Tx-Ty\|^2+c\|(I-T)x-(I-T)y\|^2\le\|x-y\|^2. \tag{5.2}
$$

**证明。** 由于 $u=\gamma(Bx-By)$，余强单调性和平方展开给出
$$
\|Fx-Fy\|^2
=\|x-y\|^2-2\gamma\langle Bx-By,x-y\rangle+\gamma^2\|Bx-By\|^2
\le\|x-y\|^2-a\|u\|^2.
$$
对 $Fx,Fy$ 使用命题 2.9 的预解算子平方和不等式，得 $\|Tx-Ty\|^2+\|v\|^2\le\|Fx-Fy\|^2$。相连便得式（5.1）。又有
$$
a\|u\|^2+\|v\|^2-\frac a{1+a}\|u+v\|^2
=\frac{\|a u-v\|^2}{1+a}\ge0.
$$
$u+v=(I-T)x-(I-T)y$，所以式（5.2）成立。

式（5.2）使 $T$ 非扩张，也给出它比普通非扩张多出的余量。写 $\alpha=1/(1+c)$、$V=I-(1+c)(I-T)$，则
$$
T=(1-\alpha)I+\alpha V.
$$
实际上，记 $d=x-y$、$w=(I-T)x-(I-T)y$。式（5.2）化为 $2\langle d,w\rangle\ge(1+c)\|w\|^2$，进一步展开 $\|d-(1+c)w\|^2$ 就得到 $\|Vx-Vy\|\le\|x-y\|$。这种由恒等映射与非扩张映射按比例混合得到的 $T$ 称为 $\alpha$-平均映射。

## 5.3 残差趋零之后

若 $z$ 是不动点，把 $y=z$ 代入式（5.2），就知道迭代点到 $z$ 的距离不增。但距离不增本身不能排除在几个方向之间来回移动。下面先把从平方估计到弱收敛需要的事实单独证明。

**引理 5.4（非扩张迭代的弱收敛判据）。** 设 $T:H\to H$ 非扩张且不动点集 $Z=\{z:Tz=z\}$ 非空。若 $x_{k+1}=Tx_k$ 且 $\|x_k-Tx_k\|\to0$，则 $(x_k)$ 弱收敛到某个 $z\in Z$。

**证明。** 对 $z\in Z$ 有 $\|x_{k+1}-z\|\le\|x_k-z\|$，因此这些距离对每个 $z$ 都有极限，且序列有界。为说明可提取弱收敛子列，取 $(x_k)$ 的闭线性张成空间。它由可数个向量生成，可以对生成向量依次做 Gram–Schmidt，丢掉落在旧张成空间里的向量，得到张成稠密子空间的有限或可数正交归一组。对各个坐标逐次提取收敛子列，在可数情形取对角线。若原序列的范数以 $M$ 为上界，则每个有限坐标和的平方和至多为 $M^2$，取极限后仍如此。因此极限坐标平方可和，给出闭张成空间里的某个向量。把测试向量先投影到闭张成空间，再以有限线性组合逼近，由范数有界性知这条子列弱收敛到该向量。同样的论证可用于原序列的任意子列；闭张成空间若为 $\{0\}$ 则结论直接成立。

设 $x_{k_j}\rightharpoonup p$。由于 $\|x_{k_j}-Tx_{k_j}\|\to0$，非扩张性给出
$$
\|x_{k_j}-Tp\|\le\|x_{k_j}-p\|+\|x_{k_j}-Tx_{k_j}\|.
$$
两边平方并减去 $\|x_{k_j}-p\|^2$，右边趋于零，因为 $\|x_{k_j}-p\|$ 有界。左边展开为 $\|p-Tp\|^2+2\langle x_{k_j}-p,p-Tp\rangle$，由弱收敛而趋于 $\|p-Tp\|^2$。故 $Tp=p$，即每个弱子列极限都在 $Z$。

若 $p,q\in Z$ 都是弱子列极限，由距离极限的存在性，
$$
\|x_k-p\|^2-\|x_k-q\|^2
=2\langle x_k,q-p\rangle+\|p\|^2-\|q\|^2
$$
有极限。取收敛到 $p$ 和 $q$ 的两条弱子列，分别得到 $-\|p-q\|^2$ 与 $\|p-q\|^2$，所以 $p=q$。最后，若整个序列不弱收敛到这个唯一子列极限，就有一个固定测试向量的内积不收敛，可选一条与目标值始终相差某个正数的子列。该子列仍有弱收敛子子列且只能收敛到同一个 $p$，矛盾。

**定理 5.5（前向后向分裂收敛）。** 设 $A:H\rightrightarrows H$ 极大单调，$B:H\to H$ 为 $\beta$-余强单调，且有 $z$ 满足 $0\in A(z)+B(z)$。取固定步长 $0<\gamma<2\beta$，从任意 $x_0\in H$ 出发定义
$$
x_{k+1}=J_{\gamma A}(x_k-\gamma Bx_k)\qquad(k\ge0).
$$
则 $x_k$ 弱收敛到一个解；若 $H$ 有限维，收敛在范数下成立。对任意解 $z$、任意整数 $N\ge1$，还有
$$
\begin{aligned}
\|x_N-z\|^2+c\sum_{k=0}^{N-1}\|x_{k+1}-x_k\|^2&\le\|x_0-z\|^2,\\
\|x_N-x_{N-1}\|&\le\frac{\|x_0-z\|}{\sqrt{cN}},
\qquad c=1-\frac{\gamma}{2\beta}.
\end{aligned}\tag{5.3}
$$
并且 $\sum_{k\ge0}\|Bx_k-Bz\|^2\le\|x_0-z\|^2/[\gamma(2\beta-\gamma)]$。

**证明。** 每一步有定义，且解集恰为 $T$ 的不动点集。在式（5.2）中取 $x=x_k,y=z$，对 $k$ 求和便得第一式。由于 $T$ 非扩张，
$$
\|x_{k+2}-x_{k+1}\|=\|Tx_{k+1}-Tx_k\|\le\|x_{k+1}-x_k\|,
$$
故最后一项的平方不超过前 $N$ 项平方的平均值，得第二式。它特别说明残差趋零，引理 5.4 给出弱收敛；有限维时弱收敛就是每个正交基坐标收敛，从而是范数收敛。最后在式（5.1）中仍取 $y=z$，保留 $a\|u\|^2=\gamma(2\beta-\gamma)\|Bx_k-Bz\|^2$，从 $k=0$ 求和再取极限，即得最后的估计。

残差界不是迭代点到某个解的范数误差界。一般 Hilbert 空间的结论只给弱收敛；若还想得到统一的线性速度，需要额外结构，见练习 5.5。步长上端点也不能直接包括进来，见练习 5.1。

## 5.4 一个投影梯度算例

**例题 5.6（梯度不停，合成更新停）。** 设 $C=\{(t,0):t\in\mathbb R\}$，$f(x)=\tfrac12(x_1+x_2-2)^2+x_2$，取 $A=N_C$（定义 4.4），$B=\nabla f$，$\gamma=1/2$。从 $x_0=(1,3)$ 出发，求前向后向迭代，并检查极限是否使 $B$ 为零。

**解。** $B(x)=(x_1+x_2-2,x_1+x_2-1)$。若 $d=x-y$，则 $\langle Bx-By,d\rangle=(d_1+d_2)^2$，而 $\|Bx-By\|^2=2(d_1+d_2)^2$，故可取 $\beta=1/2$；$0<\gamma<2\beta$。命题 4.5 给出 $J_{\gamma N_C}=P_C$，在本例就是把第二坐标置零。由于 $B(x_0)=(2,3)$，第一步把 $x_0$ 先移到 $(0,3/2)$，再投到 $x_1=(0,0)$。对 $k\ge1$，若 $x_k=(t_k,0)$，则 $t_{k+1}=(t_k+2)/2$，故
$$
x_k=\big(2(1-2^{-(k-1)}),0\big),\qquad k\ge1.
$$
极限 $z=(2,0)$ 的梯度是 $(0,1)$，不是零。但 $N_C(z)=\{(0,s):s\in\mathbb R\}$，可取 $(0,-1)$ 作为后向那一步的箭头，正好与梯度抵消。将目标限制在 $C$ 上，只剩 $\frac12(t-2)^2$，所以这个极限的确是约束问题的唯一最低点。

更一般地，在有限维空间中若 $g$ 是第三章的闭适当凸函数，命题 3.3 给出 $J_{\gamma\partial g}=\operatorname{prox}_{\gamma g}$ 且它在全空间有定义，因此由定理 4.3 知 $\partial g$ 极大单调。若 $f$ 另满足引理 5.2 的条件，就可用 $0<\gamma<2/L$ 做近端梯度迭代。这里 $0\in \partial g(z)+\nabla f(z)$ 等价于 $z$ 最小化 $f+g$：正向是把两个全局仿射下界相加。反向，若 $z$ 最小化 $f+g$，对任意 $v$ 满足 $g(v)<\infty$ 和任意 $0<t\le1$，由最优性与 $g$ 的凸性，
$$
0\le (f+g)(z+t(v-z))-(f+g)(z)
\le f(z+t(v-z))-f(z)+t(g(v)-g(z)).
$$
除以 $t$ 并令 $t\downarrow0$，即得 $-\nabla f(z)\in\partial g(z)$；若 $g(v)=+\infty$，所需不等式自动成立。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1**　在 $\mathbb R$ 上取 $A(x)=\{0\}$、$Bx=x/\beta$，其中 $\beta>0$。从 $x_0\ne0$ 开始，分别说明 $0<\gamma<2\beta$、$\gamma=2\beta$、$\gamma>2\beta$ 时的迭代行为。为什么这排除了在定理 5.5 中普遍纳入右端点？

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2**　取 $C=[0,\infty)^2$、$A=N_C$、$B(u,v)=(u-1,2v+2)$。证明 $B$ 为 $1/2$-余强单调。取 $\gamma=1/2$，求合成更新 $T$ 的公式、唯一解，以及从 $(-5,4)$ 出发的全体迭代点。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3**　沿用定理 5.5 的假设。证明任意两个解 $p,q$ 都有 $Bp=Bq$。对迭代定义 $a_{k+1}=(x_k-x_{k+1})/\gamma-Bx_k$。证明 $a_{k+1}\in A(x_{k+1})$，并用相邻两点之差控制 $\|a_{k+1}+Bx_{k+1}\|$。由此给出第 $N$ 步原包含式残量的上界。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4**　沿用定理 5.5 的假设，写 $T=(1-\alpha)I+\alpha V$，其中 $\alpha=1/(1+c)$、$V$ 非扩张。取固定 $\omega$ 满足 $0<\omega<1/\alpha$，考虑 $x_{k+1}=x_k+\omega(Tx_k-x_k)$。证明它的极限结论仍与定理 5.5 相同，并给出 $\sum_{k=0}^{N-1}\|Tx_k-x_k\|^2$ 的上界。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5**　设 $H\ne\{0\}$，沿用命题 5.3，但不预设有解。若还有 $\mu>0$ 使 $\langle Bx-By,x-y\rangle\ge\mu\|x-y\|^2$ 对所有 $x,y\in H$ 成立，证明 $T$ 的 Lipschitz 常数至多为 $\sqrt{1-\mu\gamma(2-\gamma/\beta)}<1$，以及包含式有唯一解且迭代在范数下几何收敛。

</div>
