# 第一百三十六章 有限非分裂抛物面的碰撞投影 Hessian 与统一局部稳定性

第135章计算有限域非分裂抛物面的锐四次延拓常数及全部复极值，并给出碰撞纤维的精确亏损分解。本章把纤维亏损写成一个加权 Hilbert 投影的平方，利用有限 Fourier 字符对其线性化完全对角化。结果是一个不随素数变大的局部二次稳定常数。为控制非线性余项，我们直接用碰撞投影对张量的范数估计，而不是要求每个点上的扰动都很小。

## 136.1 精确亏损的碰撞投影形式

保持 $p\equiv3\pmod4$ 为奇素数、$Q(u)=u_1^2+u_2^2$ 于 $V=\mathbb F_p^2$。以 $\mu=p^{-2}$ 计数概率测度，记 $\|f\|_2^2=p^{-2}\sum_u|f(u)|^2$、$\bar f=p^{-2}\sum_u f(u)$；目标空间仍为非归一计数。设 $E$ 是第135章的抛物面 Fourier 延拓，令

$$
C_p=1+\frac1p-\frac1{p^2},\qquad
\mathfrak D(f)=C_p\|f\|_2^4-\|Ef\|_4^4.
$$

在有序点对 $(u,v)$ 的空间，按守恒量 $u+v=s,Q(u)+Q(v)=q$ 分成第135章碰撞纤维 $\mathcal F(s,q)$，每个大小为 $n_{\mathcal F}\in\{1,p+1\}$。定义加权 Hilbert 范数

$$
\|F\|_{\mathcal H}^2=p^{-5}\sum_{\mathcal F}n_{\mathcal F}
\sum_{(u,v)\in\mathcal F}|F(u,v)|^2.
$$

令 $\mathcal P F$ 在各纤维上取该纤维平均值，$\mathcal R=I-\mathcal P$。因每个纤维内的权重常数，$\mathcal P$ 恰为到纤维常数子空间的正交投影。所以

$$
\|\mathcal R F\|_{\mathcal H}^2=
p^{-5}\sum_{\mathcal F}\left[n_{\mathcal F}\sum_{\mathcal F}|F|^2-
\left|\sum_{\mathcal F}F\right|^2\right].
$$

将第135章的精确分解改写为（$f\otimes g(u,v)=f(u)g(v)$）

$$
\boxed{\mathfrak D(f)=p^{-2}\big\||f|^2-\|f\|_2^2\big\|_2^2+
\|\mathcal R(f\otimes f)\|_{\mathcal H}^2.}
$$

由正交投影压缩及 $n_{\mathcal F}\le p+1$，有

$$
\boxed{\|\mathcal R(f\otimes g)\|_{\mathcal H}\le
\sqrt{1+1/p}\,\|f\|_2\|g\|_2.}
$$

这条双线性估计在之后对小扰动的控制中保留了与素数无关的常数。特别 $1\otimes1$ 为纤维常数，故在 $\mathcal R$ 的核中。

## 136.2 线性碰撞代价按 Fourier 模式对角化

令 $Lh(u,v)=h(u)+h(v)$。我们计算线性化平方代价 $\|\mathcal R Lh\|_{\mathcal H}^2$。平移 $u,v$ 同时加 $z\in V$，其纤维参数变成 $(s+2z,q+2z\cdot s+2Q(z))$，所以该平移在 $\mathcal H$ 中为酉作用并与 $\mathcal R$ 交换。有限 Fourier 字符 $\chi_k(u)=\chi(k\cdot u)$，$k\in V$，在概率 $\mu$ 下构成正交规范基。由于 $\chi_k(u+z)=\chi(k\cdot z)\chi_k(u)$，$\mathcal R L\chi_k$ 是上述点对平移的相同本征字符。不同 $k$ 的本征字符不同，酉性意味着其内积为零（选 $z$ 使两个特征值不同即可）。常数模式 $k=0$ 被 $\mathcal R L$ 消去。

因此只需计算任意 $k\ne0$ 的代价。因为 $\sum_u\chi_k(u)=0$，$\sum_u|\chi_k(u)|^2=p^2$，有

$$
\sum_{u,v}|\chi_k(u)+\chi_k(v)|^2=2p^4,\qquad
\sum_u|2\chi_k(u)|^2=4p^2 .
$$

权重为 $p+1$（非对角）或1（对角），故带纤维权重的总项为 $p^{-5}[(p+1)2p^4-p\cdot4p^2]=2+2/p-4/p^2$。

要计算投影扣去的平方和，把 $u=s/2+w,v=s/2-w$，纤维对应 $Q(w)=r$，其中 $r=q/2-Q(s)/4$。则

$$
\sum_{\mathcal F(s,q)}L\chi_k=
2\chi(k\cdot s/2)\sum_{Q(w)=r}\chi(k\cdot w).
$$

原因是 $w$ 和 $-w$ 都遍历同一纤维参数圆。记 $B_k(r)=\sum_{Q(w)=r}\chi(k\cdot w)$。对 $r$ 作非归一 Fourier 变换，用一维有限字符正交给

$$
\sum_r|B_k(r)|^2=
\frac1p\sum_{t\in\mathbb F_p}
\left|\sum_{w\in V}\chi(k\cdot w+tQ(w))\right|^2.
$$

$t=0$ 项为0，因为 $k\ne0$；对 $t\ne0$，完成平方并应用第134章的一维 Gauss 和大小 $\sqrt p$，二维乘积模为 $p$。故 $\sum_r|B_k(r)|^2=p(p-1)$。从而投影扣去的总项为 $p^{-5}\cdot4p^2\cdot p(p-1)=4/p-4/p^2$。

二者相减，对每个非零字符有 $\|\mathcal R L\chi_k\|_{\mathcal H}^2=2-2/p$；由正交性和 Parseval 得出精确恒等式

$$
\boxed{\|\mathcal R Lh\|_{\mathcal H}^2
=(2-2/p)\|h-\bar h\|_2^2.}
$$

这里没有遗漏其他零方向：不同离散二次相位与线性相位构成有限调制参数，而不是连续可微的参数族，所以在每个极值附近，只有整体复常数是线性判据的退化方向。

## 136.3 亏损的精确二阶项

在常数极值 $f=1$ 附近，取任意复扰动 $h$、实参数 $\epsilon$，写 $f_\epsilon=1+\epsilon h$。有

$$
|f_\epsilon|^2-\|f_\epsilon\|_2^2=
2\epsilon\operatorname{Re}(h-\bar h)
+\epsilon^2(|h|^2-\|h\|_2^2),
$$

$$
\mathcal R(f_\epsilon\otimes f_\epsilon)
=\epsilon\mathcal R Lh+\epsilon^2\mathcal R(h\otimes h).
$$

取平方并使用第2节恒等式，得到对固定 $p,h$ 的极限

$$
\lim_{\epsilon\to0}\epsilon^{-2}\mathfrak D(1+\epsilon h)
=(2-2/p)\|h-\bar h\|_2^2+
\frac4{p^2}\|\operatorname{Re}(h-\bar h)\|_2^2.
$$

若写 $h-\bar h=a+ib$，其中 $a,b$ 实且均值0，则二阶系数对实模方向为 $2-2/p+4/p^2$，对虚相位方向为 $2-2/p$；二阶导数本身是这些系数的两倍。两者在 $p\ge3$ 时都至少 $4/3$。所以除整体复常数外，二阶亏损具备统一的谱隙；单纯计算二阶项还不是统一的非线性稳定性证明，下一节控制余项。

## 136.4 单位输入的局部二次界

第135章的单位范数极值族是

$$
\mathcal M=\{e^{i\theta}\chi(AQ(u)+b\cdot u):\ \theta\in\mathbb R,\ A\in\mathbb F_p,\ b\in V\}.
$$

对单位输入 $\|f\|_2=1$ 定义距离 $d=\min_{m\in\mathcal M}\|f-m\|_2$，最小值达到（有限多个调制的单位复圆）。乘以最近极值的共轭不改变亏损：这种乘子模一，且在每个碰撞纤维上的两点乘积是常数单位相位，或直接由目标 $(x,t)$ 平移得到。因而可假定最近极值为1，写 $f=1+h,\|h\|_2=d$。整体相位的最优选择使 $\bar f\ge0$ 为实数，否则旋转相位可严格减小距离；若 $\bar f=0$ 也成立。由 $\|f\|_2=1$ 立即得 $\bar h=-d^2/2$，所以

$$
\|h-\bar h\|_2^2=d^2-d^4/4 .
$$

碰撞亏损项由三角不等式、第1节双线性界和第2节谱隙满足

$$
\begin{aligned}
\sqrt{\mathfrak D(f)}
&\ge\|\mathcal R(f\otimes f)\|_{\mathcal H}\\
&\ge \sqrt{2-2/p}\,d\sqrt{1-d^2/4}
-\sqrt{1+1/p}\,d^2 .
\end{aligned}
$$

当 $d\le1/4$，使用 $2-2/p\ge4/3$、$1+1/p\le4/3$，右边至少 $d/2$（代入最大 $d$ 即可验证）。故 $\mathfrak D(f)\ge d^2/4$。

反向估计也有统一常数。因概率域有 $p^2$ 个点，$\|h\|_\infty\le p\|h\|_2=pd$，从而

$$
p^{-1}\big\||f|^2-1\big\|_2
\le 2d/p+p^{-1}\||h|^2\|_2\le 2d/p+d^2\le d
$$

于 $d\le1/4,p\ge3$。而碰撞投影上界为 $\sqrt{2-2/p}\|h-\bar h\|_2+\sqrt{1+1/p}d^2\le2d$。合并得到

$$
\boxed{\frac14d^2\le\mathfrak D(f)\le5d^2\quad
(\|f\|_2=1,\ d\le1/4),}
$$

常数独立于 $p$。值得注意的是，假设只是到极值族的概率 $L^2$ 距离小，即使个别点的扰动并不小，估计也成立。

这是一项真正的局部统一定量稳定性结果。然而它不自动说明任意小的亏损必使输入进入这个局部邻域，特别若同时让 $p$ 变化，之前固定维数的紧性论证不再足够。下一章将用显式的有限相位纠错给一个依赖 $p$ 的全局界，明确区分该全局依赖与本章的统一局部谱隙。

## 习题

<div data-mb-exercise="ch136-ex01">

证明正交投影的范数表示及张量双线性界，从第135章的亏损得到本章的精确表示。

</div>

<div data-mb-exercise="ch136-ex02">

证明点对共同平移保持加权范数和纤维投影。由此说明不同 Fourier 字符的线性碰撞像彼此正交。

</div>

<div data-mb-exercise="ch136-ex03">

逐项计算非零字符的带权总项和 Gauss 和投影扣除项，得到线性碰撞恒等式。

</div>

<div data-mb-exercise="ch136-ex04">

计算完整亏损的二阶系数，分别给出实与虚方向的谱隙以及零方向。

</div>

<div data-mb-exercise="ch136-ex05">

证明单位输入在 $d\le1/4$ 内的两侧统一二次亏损界，并说明为何无须逐点小扰动假设。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十六章)
