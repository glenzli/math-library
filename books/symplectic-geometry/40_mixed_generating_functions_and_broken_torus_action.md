# 第四十章　把很大的 Hamilton 变换切成小段，怎样把闭合轨道变成一个有限维临界点问题

上一章只能处理整体接近恒等的 Hamilton 变换，因为此时整个辛图可以由一个普通周期函数描述。对于经过长时间演化的流，初始点与终点之间的映射可能折过许多次，无法放进那一张图。但是把时间切细，每个短时演化都能用混合初末坐标的生成函数写下。把这些函数连同相邻位置和动量的配对项加起来，就可以在所有分段端点上做一次变分，将原来的轨道匹配条件统一为有限维驻点方程。

## 40.1 混合坐标生成函数的闭性

在 $T^{2n}=\mathbb R^{2n}/\mathbb Z^{2n}$ 上令 $\omega_0=\sum_{j=1}^n dq_j\wedge dp_j$。Hamilton 向量场的约定为 $\iota_{X_H}\omega_0=dH$，即 $\dot q=H_p,\dot p=-H_q$，与[第三十八章](38_torus_midpoint_generating_forms_and_flux.md)一致。设一个保辛微分同胚的等变提升记为

$$
\widetilde\phi(q,p)=(Q(q,p),P(q,p)).
$$

假设它充分接近恒等，例如位移的空间导数算子范数严格小于一。由此混合坐标映射 $(q,p)\mapsto(q,P(q,p))$ 是全局微分同胚：写 $P=p+v(q,p)$，固定 $(q,P)$ 后用 $p=P-v(q,p)$ 的压缩映射求唯一解，逆映射的光滑性由隐函数定理得到。它与格平移相容。

以 $(q,P)$ 为自变量，初末图上的一形式

$$
\alpha=(p-P)\cdot dq+(Q-q)\cdot dP
\tag{40.1}
$$

是环面上的周期一形式。直接计算

$$
d\alpha=-\sum_j dq_j\wedge dp_j+\sum_j dQ_j\wedge dP_j=0,
$$

其中中间两项 $\sum dq_j\wedge dP_j$ 相互抵消，最后等号由保辛性。因此闭性仍然是辛图条件，但全局生成函数还需要正合性。这里不能直接使用源空间中一般闭一形式自动正合的说法，因为环面有非平凡的一次上同调。

## 40.2 对短时 Hamilton 路径证明全局正合

现在要求整个路径 $\phi_s$，$0\le s\le h$，从恒等开始，由时间依赖的全局周期 Hamilton 函数 $H_s$ 生成，并在所有 $s$ 满足上述小导数条件。每刻取混合坐标 $(q,P)$ 不变，令 $x_s=(q,p_s(q,P))$，$y_s=(Q_s(q,P),P)$，满足 $y_s=\phi_s(x_s)$。一形式 $\alpha_s=(p_s-P)\cdot dq+(Q_s-q)\cdot dP$ 的时间导数恰是

$$
\partial_s\alpha_s=-\omega_0(\partial_s x_s,dx_s\,\cdot)
+\omega_0(\partial_s y_s,dy_s\,\cdot).
\tag{40.2}
$$

这是因为 $\partial_s x_s$ 只有动量分量，$\partial_s y_s$ 只有位置分量。另一方面

$$
\partial_s y_s=X_{H_s}(y_s)+D\phi_s(x_s)\partial_s x_s,\qquad
dy_s=D\phi_s(x_s)dx_s.
$$

代入 (40.2)，由 $\phi_s$ 保辛，两个随 $x_s$ 变化的贡献相消，余下 $\omega_0(X_{H_s}(y_s),dy_s\,\cdot)=d(H_s\circ y_s)$。初端 $\alpha_0=0$，所以

$$
\boxed{\alpha_h=dF,\qquad F(q,P)=\int_0^h H_s(y_s(q,P))\,ds.}
\tag{40.3}
$$

该表达式是全局周期实函数；各时刻混合坐标逆映射对参数光滑，故正常进行微分和积分。由 (40.1) 的系数比较，短时映射等价于生成方程

$$
\boxed{p=P+F_q(q,P),\qquad Q=q+F_P(q,P).}
\tag{40.4}
$$

这一约定与写作 $q\cdot P+F(q,P)$ 的第二类生成函数相容；但 $q\cdot P$ 不是全局周期函数，真正全局的对象是 $F$。证明已明确使用由同一短段 Hamilton 路径诱导的提升，而不是任意另选一个整位移的提升。

## 40.3 周期分段端点的离散作用量

设给定任意光滑 Hamilton 同位 $\phi_t$（$0\le t\le1$，初端恒等）。紧环面上的短时流及其空间导数一致趋近恒等，于是可将时间分为 $N\ge2$ 段，使每段相对流 $\phi_{t_i+s}\phi_{t_i}^{-1}$ 对整段的 $s$ 满足第 40.1 节的小导数条件。其提升由原 Hamilton 向量场在覆盖空间上的流确定，记第 $i$ 个短段终点映射为 $\widetilde\psi_i$，相应周期生成函数为 $F_i$，其中 $i=0,\ldots,N-1$。

要寻找沿原 Hamilton 同位形成可缩闭曲线的不动点，可以在覆盖空间中寻找首尾精确相同而不仅模格相同的轨道。引入 $N$ 个实端点 $x_i=(q_i,p_i)$，设 $x_N=x_0$，定义

$$
\mathcal A(x_0,\ldots,x_{N-1})=
\sum_{i=0}^{N-1}
\big[(q_{i+1}-q_i)\cdot p_{i+1}-F_i(q_i,p_{i+1})\big].
\tag{40.5}
$$

对全部端点同时加同一整数格向量，第一项增加的量因 $\sum_i(q_{i+1}-q_i)=0$ 而为零，第二项由于每个 $F_i$ 周期而不变。因此 $\mathcal A$ 下降到商流形

$$
\mathcal M=(\mathbb R^{2n})^N/\mathbb Z^{2n}_{\rm diagonal}
\cong T^{2n}\times\mathbb R^{2n(N-1)},
\tag{40.6}
$$

其中商的是对角格平移，而不是每个端点独立取模格。使用后者会让第一项失去全局意义，也会忘记闭轨道的绕数。

令下标循环取模 $N$，直接对 $q_i,p_{i+1}$ 求偏导，得到驻点方程

$$
\begin{cases}
p_i-p_{i+1}-F_{i,q}(q_i,p_{i+1})=0,\\
q_{i+1}-q_i-F_{i,P}(q_i,p_{i+1})=0.
\end{cases}
\tag{40.7}
$$

它们恰是 (40.4)，所以临界点等价于所有分段轨道依次匹配，且在覆盖空间中首尾相等。给一个这样的不动点及其初始提升，所有端点由流唯一确定；改变初始提升只改变整个 $N$ 元组的对角格平移。因此

$$
\boxed{\operatorname{Crit}(\mathcal A)\ \leftrightarrow\
\{x\in\operatorname{Fix}(\phi_1):t\mapsto\phi_t(x)\text{ 在 }T^{2n}\text{ 可缩}\}.}
\tag{40.8}
$$

环面上的环路可缩当且仅当由任一点起始的提升闭合。这一步为啥要保留首尾精确相等，在这里变成了一个轨道类别的条件，而不仅仅是代数便利。

## 40.4 Hessian 的核就是终点线性固定方向

在某个驻点，考虑所有端点的微小变化 $\delta x_i=(\delta q_i,\delta p_i)$，并要求 $\delta x_N=\delta x_0$。因为 $\mathcal M$ 是离散群的商，其切空间没有被模掉任何连续平移方向。Hessian 的核就是 (40.7) 全部方程的线性化零空间。由混合坐标全局微分同胚，单段线性化恰为

$$
\delta x_{i+1}=D\widetilde\psi_i(x_i)\delta x_i.
$$

依次代入后，闭合条件化为 $(D\phi_1(x_0)-I)\delta x_0=0$。初始切向量唯一确定其余各段切向量，所以映射至初始分量给线性同构

$$
\boxed{\ker \operatorname{Hess}\mathcal A\cong\ker(D\phi_1-I).}
\tag{40.9}
$$

因此非退化不动点恰对应非退化的普通有限维临界点。这不需要每段的生成函数单独是 Morse 函数。例如某些短段是恒等，并不会妨碍合成终点非退化时整个作用量满足 Morse 条件。

## 40.5 相对端点坐标使无穷远呈二次型

以 $x=x_0$ 模格作为基底坐标，令 $\xi_i=q_i-q_0,\eta_i=p_i-p_0$（$1\le i\le N-1$），令首尾的 $\xi_0=\xi_N=\eta_0=\eta_N=0$。代入 (40.5) 得

$$
\mathcal A(x,\xi,\eta)=\mathcal Q(\xi,\eta)+R(x,\xi,\eta),\qquad
\mathcal Q=\sum_{j=1}^{N-1}(\xi_j-\xi_{j-1})\cdot\eta_j,
\tag{40.10}
$$

其中 $R$ 是 $-\sum_i F_i(q_0+\xi_i,p_0+\eta_{i+1})$。该函数及其在实纤维坐标上的一阶导数全局有界，因为每个 $F_i$ 周期光滑且 $N$ 有限。

纤维中的差分线性映射 $\xi\mapsto (\xi_j-\xi_{j-1})_{j=1}^{N-1}$ 是可逆的（逆是部分和）。令 $\zeta_j=\xi_j-\xi_{j-1}$，则 $\mathcal Q=\sum_j\zeta_j\cdot\eta_j$，再取 $u=(\zeta+\eta)/2,v=(\zeta-\eta)/2$，有

$$
\mathcal Q=|u|^2-|v|^2,\qquad \dim u=\dim v=n(N-1).
\tag{40.11}
$$

故纤维二次型非退化且具有同数的正、负方向。原来的 $\mathcal A$ 定义在非紧流形上，既不必有全局最小值也不必有全局最大值；例如 $F_i=0$ 时本身就是不定二次型。下一章将借它在无穷远处的明确结构，改用相对 Morse 理论而不是紧流形的最小最大值论证。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 在二维环面上取自治 Hamilton 函数 $H(p)$，一段时长为 $h$。求 $(Q,P)$ 及混合生成函数，验证 (40.4)。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 对 $n=1,N=3$，写出 $\mathcal Q$ 在 $(\xi_1,\xi_2,\eta_1,\eta_2)$ 坐标下的 Hessian，说明它的秩及正负指数。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 在二维环面取两个依次作用的短段，生成函数分别为 $F_0(q,P)=\varepsilon\cos(2\pi q)$、$F_1(q,P)=\varepsilon\cos(2\pi P)$，非零 $\varepsilon$ 足够小。求所有覆盖空间闭合的分段轨道（模对角平移），并验证对应不动点均非退化。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 若各段提升都为恒等，求离散作用量临界集与 Hessian 核维数；为什么实纤维二次型非退化并不意味着整个作用量非退化？

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 对两个短段的任意生成函数，证明只给定初始切向量就能唯一恢复驻点方程的单段线性化解，并写出整个周期线性化的首尾条件。

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
