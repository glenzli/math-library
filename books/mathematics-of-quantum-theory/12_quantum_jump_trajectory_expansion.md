# 第十二章　同一条主方程怎样拆成带时间的跳跃记录

主方程给的是忘掉所有中途记录后的平均状态。若指定一种逐次登记的方式，还可以问：一段时间里完全没有记录的概率是多少，若在两个时刻分别登记了哪一类事件，末态又如何更新？这些概率不是从平均状态里唯一读出的。本章先把有限矩阵生成元拆成两部分，证明按事件数展开的级数确实是一组概率，再说明为什么用不同的标签记录规则仍能得到同一平均轨迹。

## 12.1 没有登记事件时，也要更新状态

沿用第九章的有限维 Lindblad 表示，记 Hamiltonian 为 $H=H^\dagger$、跳跃矩阵为 $J_1,\ldots,J_q$。把生成元写成
$$
\mathcal L=\mathcal A+\mathcal J,\quad
K=-iH-\tfrac12\sum_j J_j^\dagger J_j,\quad
\mathcal A(X)=KX+XK^\dagger,\quad
\mathcal J(X)=\sum_j \mathcal J_j(X),\quad
\mathcal J_j(X)=J_jXJ_j^\dagger.
$$
记 $N_t=e^{tK}$，有 $e^{t\mathcal A}(X)=N_t X N_t^\dagger$，可直接由求导验证。因为 $K^\dagger+K=-\sum_j J_j^\dagger J_j$，对任意向量 $\xi$
$$
\frac{d}{dt}\|N_t\xi\|^2=-\sum_j\|J_jN_t\xi\|^2 ,
$$
故 $N_t$ 是压缩算子。这里 $e^{t\mathcal A}$ 完全正，却一般不保迹；迹的下降正是稍后“不曾发生事件”这一条件的概率损失。

## 12.2 有序时间积分是归一化的概率和

对 $m\ge1$ 取时间 $0<t_1<\cdots<t_m<t$ 及标签 $j_1,\ldots,j_m$。定义与完整记录对应的乘积
$$
B_{\mathbf j,\mathbf t}
  =N_{t-t_m}J_{j_m}N_{t_m-t_{m-1}}\cdots J_{j_1}N_{t_1}.
\tag{12.1}
$$
$m=0$ 时解释成单一记录 $B=N_t$。时间积分只在严格有序的单纯形上取，不能再除一次阶乘。

**定理 12.1（轨迹展开）。** 对密度矩阵 $\rho_0$，
$$
e^{t\mathcal L}\rho_0
=\sum_{m=0}^\infty\ \sum_{\mathbf j}
  \int_{0<t_1<\cdots<t_m<t}
        B_{\mathbf j,\mathbf t}\rho_0 B_{\mathbf j,\mathbf t}^\dagger
        \,dt_1\cdots dt_m .
\tag{12.2}
$$
级数在任意有界时间段按迹范数绝对收敛。取迹给有序记录的联合概率密度；按该密度平均归一化末态，恢复未加条件的 $e^{t\mathcal L}\rho_0$。

**证明。** 记 $S_t=e^{t\mathcal A}$、$\Phi_t=e^{t\mathcal L}$。对 $S_{t-u}\Phi_u$ 求导并积分，得
$$
\Phi_t=S_t+\int_0^t S_{t-u}\mathcal J\Phi_u\,du .
$$
把积分内的 $\Phi_u$ 反复代入该式，出现从右到左按时间排序的 $S$ 和 $\mathcal J_j$，恰给出（12.1）各项。对任意矩阵 $X$，有 $\|A X B\|_1\le\|A\|\|B\|\|X\|_1$，可沿 $X$ 的奇异值分解验证。因而 $S_u$ 的迹范数算子范数不超过一，$\|\mathcal J_j\|_{1\to1}\le\|J_j\|^2$。令 $\Lambda=\sum_j\|J_j\|^2$。第 $m$ 层的迹范数绝对和，施于 $X$ 时至多为 $(t\Lambda)^m\|X\|_1/m!$，由有序时间单纯形的体积得到。迭代余项同样受该阶乘界控制，只多出有界时间段上 $\Phi_u$ 的范数上界，故趋于零，给（12.2）。

所有被积矩阵非负，迹也是非负密度。第九章的保迹性使它们的总积分为一，所以在每段固定时间内只能出现有限个事件的记录已被归一化。对迹为正的记录，把其末态矩阵除以该迹得到条件态，再按原迹作概率权重求和会恢复（12.2）。不同时间窗口的记录也相容：固定早先记录后，所有后来扩展项之和把早先的未归一化态送过 $\Phi_u$，保迹性使该早先记录的边缘概率不变。

## 12.3 等候分布与跳跃标签

由（12.2）的零事件项，初态 $\rho$ 出发的首次等待生存函数为
$$
S_\rho(t)=\operatorname{tr}(N_t\rho N_t^\dagger),\qquad
-S_\rho'(t)=\sum_j\operatorname{tr}(J_jN_t\rho N_t^\dagger J_j^\dagger).
\tag{12.3}
$$
求导时用 $K^\dagger+K=-\sum J_j^\dagger J_j$ 与迹循环性即可。第 $j$ 项正是首次事件在该时刻带标签 $j$ 的概率密度：把它作为一次 $\mathcal J_j$ 插入，在此后对所有扩展记录求和，保迹性不再引入因子。在等待未结束的条件下，用 $\rho_t^{(0)}=N_t\rho N_t^\dagger/S_\rho(t)$ 作瞬时状态，则标签 $j$ 的条件速率为 $\operatorname{tr}(J_j^\dagger J_j\rho_t^{(0)})$。并非每个初态都必发生一次事件；若 $S_\rho(\infty)>0$，这一部分概率对应永远等不到。

**例题 12.2（两能级只可能记录一次）。** 取 $H=0$、$J=\sqrt\gamma\,|0\rangle\langle1|$、$\gamma>0$。若初态在激发态 $|1\rangle$，则 $S_\rho(t)=e^{-\gamma t}$，首次事件密度是 $\gamma e^{-\gamma t}$。一旦跳跃，状态变成 $|0\rangle$，在这个态上 $J$ 为零且无事件演化不改状态，故不能再出现第二次登记。若初态有处于基态的成分，出现至少一次的总概率也未必是一。

如果用一个酉矩阵混合标签 $J_j$，$\sum_j\mathcal J_j$ 与 $\sum_jJ_j^\dagger J_j$ 这两项都不变，因此忘掉标签后的动力学乃至总事件数的分布都不变；具体标签的概率一般变化。这里指定的是对一个有限半群的某种记录分解，不声称未观察到的实际装置必采用它。量子光学中的原始波函数分解可参阅 [Dalibard、Castin 与 Mølmer](https://doi.org/10.1103/PhysRevLett.68.580)。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**12.1** 初态为单位纯态向量 $\xi$。将尚无事件时的向量写成 $\psi(t)=N_t\xi/\|N_t\xi\|$，求它的非线性常微分方程，并核对单位范数保持。

</div>

<div data-mb-exercise="ch12-ex02">

**12.2** 对例题 12.2 取任意两能级初态 $\rho=(\rho_{ij})$。求到 $t$ 为止无事件的概率及条件矩阵，及恰有一次事件的概率和条件末态。概率是否读到了初始相干？

</div>

<div data-mb-exercise="ch12-ex03">

**12.3** 取 $J=\sqrt\gamma U$，其中 $U$ 为等维酉矩阵，且 $UH=HU$。求总事件数分布，并给出条件于恰有 $m$ 次事件的时间密度与末态。

</div>

<div data-mb-exercise="ch12-ex04">

**12.4** 取 $H=0$、$J_1=\sqrt\gamma|0\rangle\langle1|$、$J_2=\sqrt\gamma|1\rangle\langle0|$，从 $|0\rangle$ 出发。将标签换为 $(J_1+J_2)/\sqrt2,(J_1-J_2)/\sqrt2$，比较两套首次标签密度及首次时间分布。

</div>

<div data-mb-exercise="ch12-ex05">

**12.5** 设 $N(t)$ 为 $[0,t]$ 中出现的事件数。只积分最早的 $m$ 次事件，并把之后的记录边缘化，给出 $\mathbb P(N(t)\ge m)\le(\Lambda t)^m/m!$ 的证明。

</div>
