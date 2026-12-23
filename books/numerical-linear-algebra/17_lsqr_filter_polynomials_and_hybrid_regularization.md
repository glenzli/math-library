# 第十七章　残差一路变小，为什么含噪最小二乘反而会越算越坏

一条观测方向对应的奇异值若很小，其数据噪声虽难察觉，除以这个小奇异值后却能在答案里变成很大的分量。LSQR 的头几步未必立刻拟合这种方向，继续迭代从数据上看越来越好，从答案上看却可能先有用、再被噪声拖坏。本章用一个多项式读出每一步真正拟合了哪些方向，再给迭代空间里加入可校验的正则化。

## 17.1　每一奇异方向有自己的残差倍率

沿用[第十六章](16_golub_kahan_bidiagonalization_and_lsqr.md)的 $C=A^\mathsf TA$、$V_k,\bar B_k$ 和非平凡 LSQR 迭代 $x_k$，均讨论精确运算。取一份薄奇异值分解 $A=\sum_{i=1}^r\sigma_i u_i v_i^\mathsf T$，其中 $\sigma_i>0$，这里的 $u_i,v_i$ 是奇异向量，不是双对角化基。写 $b=\sum_i b_i u_i+b_\perp$，$b_\perp\in\ker A^\mathsf T$。

**定理 17.1（LSQR 残差的 Ritz 多项式）。** 若已经生成 $k$ 维的迭代空间，存在 $q_k$（$\deg q_k\le k,\ q_k(0)=1$）使
$$
b-Ax_k=q_k(AA^\mathsf T)b,\qquad
x_k=\sum_{i=1}^r\frac{1-q_k(\sigma_i^2)}{\sigma_i}\,b_i v_i .
\tag{17.1}
$$
$q_k$ 正是让 $\sum_i |b_i|^2 |q(\sigma_i^2)|^2$ 最小的这类多项式。若 $J_k=V_k^\mathsf TC V_k$ 的特征值为 $\theta_1,\ldots,\theta_k>0$（含重数），则
$$
q_k(z)=\prod_{j=1}^k(1-z/\theta_j).
\tag{17.2}
$$

**证明。** 由 Krylov 空间的刻画，$x_k=p_{k-1}(C)A^\mathsf Tb$，令 $q_k(z)=1-zp_{k-1}(z)$。关系 $AC^j=(AA^\mathsf T)^j A$ 或直接代入奇异向量，给出 (17.1)。每个同类 $q$ 可写 $1-zp(z)$，其中 $\deg p\le k-1$，故残差极小化等价于在给出的谱权重上极小化；左零空间惩罚 $\|b_\perp\|_2^2$ 与 $q$ 无关。$k$ 维 Krylov 张成的前 $k$ 项线性无关，因此多项式 $p$ 到候选向量的映射为单射，加上投影空间中 $C$ 正定，最优多项式唯一。

为得 (17.2)，记 $w_1$ 为 $V_k$ 首列，即 $A^\mathsf Tb$ 归一。只要 $j<k$，$C^j w_1\in\operatorname{span}(V_k)$，所以归纳有
$$
V_k^\mathsf T C^j w_1=J_k^j e_1\qquad(0\le j\le k).
$$
最后一步仍成立，因为在乘上那一次 $C$ 前，$C^{k-1}w_1$ 已在投影空间中。令 $q(z)=\det(I-zJ_k^{-1})$，Cayley–Hamilton 给 $q(J_k)=0$，于是 $V_k^\mathsf T q(C)A^\mathsf Tb=0$。对这个 $q$，右式正是正规残差在迭代空间的正交条件；正定性使该驻点为唯一最小者。由此得到 (17.2)。也可用双对角关系读出 $J_k=\bar B_k^\mathsf T\bar B_k$（零步停止时用相应的 $B_k$）。

(17.1) 中的滤波倍率由 Ritz 值而不是预先排序的真实奇异值决定。权重 $|b_i|^2$ 会改变迭代空间，因此不能笼统认为所有大奇异值方向必定先拟合、小奇异值方向必定被抑制。

## 17.2　最短数据残差未必离真正答案最近

设真实解为 $x_\star=(1,0)^\mathsf T$，矩阵 $A=\operatorname{diag}(1,\varepsilon)$，其中 $0<\varepsilon<1$；观测为 $b=(1,\delta)^\mathsf T$，$\delta>0$ 是小噪声。第一步在 $\operatorname{span}(1,\varepsilon\delta)$ 内取倍数 $t$。把 $x_1=t(1,\varepsilon\delta)^\mathsf T$ 代入残差平方并微分，得
$$
t=\frac{1+\varepsilon^2\delta^2}{1+\varepsilon^4\delta^2},\qquad
x_2=(1,\delta/\varepsilon)^\mathsf T .
\tag{17.3}
$$
确实，两个不同的正特征值及两个非零数据分量使第二步的空间已是整个平面。第一步的误差是 $(t-1,t\varepsilon\delta)$，其中 $t-1=O(\varepsilon^2\delta^2)$；取固定 $\delta$、$\varepsilon\downarrow0$ 时，这份误差趋零，而第二步误差长度 $\delta/\varepsilon$ 发散。与此同时第二步的数据残差恰为零，比第一步更小。这就是半收敛的一个可完全计算的例子。

若已知噪声水平不超过 $\eta$，一种停止规则是第一次 $\|b-Ax_k\|_2\le\tau\eta$ 时停下（$\tau>1$）。在 (17.3) 中令 $\eta=\delta$，取第一步候选中的 $t=1$ 已使残差至多 $\delta(1-\varepsilon^2)$，所以真正第一步满足门槛。若 $\tau\delta<\|b\|_2$，零步尚未满足，规则便停在第一步。不过小数据残差本身不能推出小参数误差；若模型误差未计入噪声预算，门槛甚至可能始终到不了。

## 17.3　混合方法：先限方向，再约束低奇异值的放大

给定 $\gamma>0$，定义完整正则化能量
$$
\Phi_\gamma(x)=\|Ax-b\|_2^2+\gamma\|x\|_2^2.
$$
设 $x_\gamma$ 为它在全空间的唯一极小者。在 LSQR 的空间里也做同样的正则化，而不是只调迭代次数。

**命题 17.2（投影 Tikhonov 的证书与固定子空间噪声界）。** 在 $\operatorname{span}(V_k)$ 内的极小者 $x_{k,\gamma}=V_k y_{k,\gamma}$ 满足
$$
(\bar B_k^\mathsf T\bar B_k+\gamma I)y_{k,\gamma}
=\bar B_k^\mathsf T\beta_1e_1.
\tag{17.4}
$$
它使下式右端在该子空间内最小：
$$
\Phi_\gamma(x)-\Phi_\gamma(x_\gamma)
=\|A(x-x_\gamma)\|_2^2+\gamma\|x-x_\gamma\|_2^2 .
\tag{17.5}
$$
对于同一个固定的正交子空间 $V$，若只改变数据 $b\mapsto b+\Delta b$，正则化解的差至多为 $\|\Delta b\|_2/(2\sqrt\gamma)$。

**证明。** 正交列保证 $\|V_k y\|=\|y\|$，而数据残差由 (16.2) 等于小问题残差，一阶变分得 (17.4)。在全空间，$(A^\mathsf TA+\gamma I)x_\gamma=A^\mathsf Tb$。对 $\Phi_\gamma$ 以 $x_\gamma$ 展开，线性交叉项由此等式消掉，故 (17.5)；空间随步数嵌套时，正则化目标值单调不升。最后对固定 $V$ 用长方阵 $AV$ 的奇异值分解，数据扰动到系数扰动的奇异方向倍率为 $s/(s^2+\gamma)$。由 $s^2+\gamma\ge2s\sqrt\gamma$，其最大值不超过 $1/(2\sqrt\gamma)$，且 $V$ 本身不放大范数。

必须保留「固定 $V$」：若用扰动后的数据重新生成 Krylov 空间，不仅右端变了，投影空间也变了，上一条噪声界不能直接照抄过去。最后一题会展示即使第一步也可能失去该常数。

## 习题

<div data-mb-exercise="ch17-ex01">

**习题 17.1。** 对 $A=\operatorname{diag}(3,1)$、$b=(1,1)^\mathsf T$，直接求第一步最小二乘解和残差。再计算 $J_1$ 与 $q_1$，用两种方式核对结果。

</div>

<div data-mb-exercise="ch17-ex02">

**习题 17.2。** 在 (17.3) 中取 $\varepsilon=1/100,\ \delta=1/10$。若噪声预算为 $\eta=\delta$、阈值因子为 $\tau=2$，停止规则在哪一步停止？界出该步的参数误差，并与第二步比较。

</div>

<div data-mb-exercise="ch17-ex03">

**习题 17.3。** 对固定的正交投影空间 $V$，何时 命题 17.2 中的噪声放大上界 $1/(2\sqrt\gamma)$ 能取等？用一维小矩阵 $AV=(1/2)$、$\gamma=1/4$ 验证。

</div>

<div data-mb-exercise="ch17-ex04">

**习题 17.4。** 取 $A=\operatorname{diag}(2,1)$、$b=(1,1)^\mathsf T$、$\gamma=1$。求第一步混合解和完整 Tikhonov 解，并分别用目标值差及 (17.5) 计算两者之间的正则化误差。

</div>

<div data-mb-exercise="ch17-ex05">

**习题 17.5。** 取 $A=\operatorname{diag}(1,1/2)$、$\gamma=1$，并在每份数据 $b_h=(h,1)^\mathsf T$ 上重新生成一步的 Krylov 空间，记混合解为 $x_{1,\gamma}(b_h)$。证明该数据到解的映射在 $h=0$ 附近不满足固定子空间的 Lipschitz 常数 $1/2$。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
