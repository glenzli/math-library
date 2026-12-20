# 第四章　噪声预算给定时，怎样选一把软的滤波尺

设仪器有两路读数。模型说第一路应是未知量第一坐标的三倍，第二路应为零，仪器却报出了 $(12,3)^{\mathsf T}$。把第一坐标取成 $4$，第一路就能对上，但两路合起来的误差仍有 $3$。再怎么改未知量，也抹不掉第二路的偏差。现在，如果不想让解一味追着读数跑，而打算用软正则化把它往零收一点，第一路便也会留下一份残差。预算给的是 $5$，最多能收多少？如果预算恰好是 $3$，还能收一点吗？逐个试参数，也许能碰到一个不超支的值，却不能告诉我们是否已经收得最多。要回答这个问题，得先弄清参数变动时，残差怎样从一个值走到另一个值。

## 4.1 在奇异方向上做软缩小

在对角模型中，小的对角元会放大对应的读数扰动。一般矩阵不一定沿原有坐标逐项作用，但奇异值分解能找出一对合适的坐标系：一套描述未知量，另一套描述读数。以下 $\|\cdot\|$ 都表示所在空间的欧氏范数。

**定义 4.1（标准 Tikhonov 解与残差）。** 设 $m,n$ 为正整数，$A\in\mathbb R^{m\times n}$，$b\in\mathbb R^m$。给定 $\alpha>0$，使下式达到最小值的向量称为参数 $\alpha$ 下的标准 Tikhonov 解：
$$
J_\alpha(x)=\|Ax-b\|^2+\alpha\|x\|^2,\qquad x\in\mathbb R^n.
$$
若这个向量唯一，记为 $x_\alpha$，并把 $\rho(\alpha)=\|Ax_\alpha-b\|$ 称为它的残差范数。预算核对的是 $\rho(\alpha)$，不是包含惩罚项的 $J_\alpha(x_\alpha)$。

沿用第 3.1 节的实矩阵奇异值分解 $A=\sum_{i=1}^r\sigma_i u_i v_i^{\mathsf T}$，其中 $r=\operatorname{rank}A$，$\sigma_i>0$，左右奇异向量分别正交归一。记 $b_\parallel=Q_rb$、$b_\perp=Q_\perp b$，即 $b$ 在值域与其正交补中的两个分量；秩为零时正奇异方向的和为空。

**命题 4.2（正则解的滤波公式）。** 设 $m,n$ 为正整数，$A\in\mathbb R^{m\times n}$，$b\in\mathbb R^m$。对上述形式的奇异值分解，记 $c_i=u_i^{\mathsf T}b$。对每个 $\alpha>0$，定义 4.1 中的最小化问题有且仅有一个解，且
$$
x_\alpha=\sum_{i=1}^r\frac{\sigma_i c_i}{\sigma_i^2+\alpha}v_i,
\qquad
Ax_\alpha=\sum_{i=1}^r\frac{\sigma_i^2}{\sigma_i^2+\alpha}c_i u_i.
\tag{4.1}
$$

**证明。** 定义 4.1 用的正是第 3.4 节在有限维欧氏空间上最小化的同一个目标，其唯一解 $S_\alpha b$ 已由式 (3.5) 确定。把该式中的两个因子合起来，就得到式 (4.1) 的第一式。再逐项用 $Av_i=\sigma_i u_i$，得到第二式。

相对于第 3.4 节的软缩小公式，这里新写出来的是拟合值 $Ax_\alpha$：每个可拟合读数方向上的保留比例为 $\sigma_i^2/(\sigma_i^2+\alpha)$，有限的正参数下严格介于 $0$ 与 $1$ 之间。核空间分量按式 (3.5) 取零，它只增加惩罚，不改善数据拟合。

## 4.2 残差的下限和上限

命题 3.2 在 $k=r$ 时给出了最小残差 $\|b_\perp\|$：每个 $Ax$ 都在值域内，所以对任意 $x$，
$$
\|Ax-b\|^2=\|Ax-b_\parallel\|^2+\|b_\perp\|^2.
\tag{4.2}
$$
第一项可取到零；这个下限只由模型与读数决定。现在问：只用正参数的 Tikhonov 解，能不能达到它？

**命题 4.3（残差曲线）。** 设 $m,n$ 为正整数，$A\in\mathbb R^{m\times n}$，$b\in\mathbb R^m$。将 $b$ 正交分解为 $b=b_\parallel+b_\perp$，其中 $b_\parallel\in\operatorname{ran}A$，$b_\perp\perp\operatorname{ran}A$。按定义 4.1 取每个 $\alpha>0$ 的残差范数 $\rho(\alpha)$。则 $\rho$ 在 $(0,\infty)$ 上连续、非减，且
$$
\lim_{\alpha\downarrow0}\rho(\alpha)=\|b_\perp\|,
\qquad
\lim_{\alpha\to\infty}\rho(\alpha)=\|b\|.
$$
若 $b_\parallel\ne0$，则 $\rho$ 严格递增，且每个 $\alpha>0$ 都满足 $\|b_\perp\|<\rho(\alpha)<\|b\|$。若 $b_\parallel=0$，则对每个 $\alpha>0$ 都有 $\rho(\alpha)=\|b\|$。

**证明。** 在这里的实矩阵和正参数条件下，使用命题 4.2 的式（4.1）。将 $Ax_\alpha$ 与 $b=b_\perp+\sum_{i=1}^r c_i u_i$ 相减，再按式（4.2）计算：
$$
\rho(\alpha)^2=\|b_\perp\|^2+
\sum_{i=1}^r c_i^2\left(\frac{\alpha}{\sigma_i^2+\alpha}\right)^2.
\tag{4.3}
$$
每个比例都连续，而且可以写成 $1-\sigma_i^2/(\sigma_i^2+\alpha)$。它在正参数上介于 $0$ 与 $1$ 之间，并随 $\alpha$ 严格增大。因此每个平方项非减；只要某个 $c_i\ne0$，就至少有一项严格增大。有限求和后再取非负平方根，得到连续性和相应的单调性。

当 $\alpha\downarrow0$ 时，每个比例都趋于 $0$；当 $\alpha\to\infty$ 时，每个比例都趋于 $1$。对有限和取极限，并用 $\|b\|^2=\|b_\perp\|^2+\sum_{i=1}^r c_i^2$，就得到两个端点。若 $b_\parallel\ne0$，至少有一个 $c_i^2>0$，比例严格介于 $0$ 与 $1$ 便使两个端点不等式都严格。若 $b_\parallel=0$，所有 $c_i$ 都为零，式（4.3）只剩下 $\|b_\perp\|^2=\|b\|^2$。

所以，在读数有可拟合分量时，下限只能从正参数一侧逼近。另一端的 $\|b\|$ 也不是某个很大的正参数所给出的值，而是把拟合值逐渐压向零时的极限。

## 4.3 用噪声预算定参数

如果读数满足 $b=Ax^\dagger+e$，并且测量条件给出了噪声上界 $\|e\|\le\delta$，那么把 $x^\dagger$ 代入式（4.2），便有 $\|b_\perp\|\le\delta$。但这是一个非严格不等式，不能保证正参数留下的残差也能压到 $\delta$。反过来，如果算出的下限比声称的噪声上界还大，这个模型和这个上界就不能同时成立。继续调参数不会改变下限。

设给定的残差预算为 $\eta\ge0$。它可以取噪声上界 $\delta$，也可以是另行规定的容许误差。我们把 $\rho(\alpha)\le\eta$ 的正参数称为可行参数。在可行范围内，若有最大的参数，就用它：这样各正奇异方向的缩小比例最强，而读数残差仍不超支。沿用第 3.2 节的区分，在 $b=Ax^\dagger+e$ 的模型里，这条规则核对的是 $\|Ax_\alpha-b\|$，并不是在最小化 $\|x_\alpha-x^\dagger\|$。例如，若 $Ah=0$，则把真解换成 $x^\dagger+h$ 不会改变读数，却可能改变解误差。

**定理 4.4（预算阈值）。** 设 $m,n$ 为正整数，$A\in\mathbb R^{m\times n}$，$b\in\mathbb R^m$，$\eta\ge0$。令 $\rho$ 为定义 4.1 的残差函数，$b_\perp$ 为 $b$ 在 $(\operatorname{ran}A)^\perp$ 上的正交分量，并记
$$
L=\|b_\perp\|,\qquad U=\|b\|,\qquad
S_\eta=\{\alpha>0:\rho(\alpha)\le\eta\}.
$$
方程 $\rho(\alpha)=\eta$ 有唯一正解 $\alpha_*$ 当且仅当 $L<\eta<U$。此时 $S_\eta=(0,\alpha_*]$，所以 $\alpha_*$ 是最大的可行正参数。其余情况如下：

- 若 $L<U$，则 $\eta\le L$ 时 $S_\eta$ 为空，$\eta\ge U$ 时 $S_\eta=(0,\infty)$。这两种情况下等式都没有正解。
- 若 $L=U$，则 $\eta<L$ 时 $S_\eta$ 为空，$\eta\ge L$ 时 $S_\eta=(0,\infty)$。等式在 $\eta=L$ 时对每个正参数成立，在 $\eta\ne L$ 时没有正解。

**证明。** 由正交分解，$U^2=L^2+\|b_\parallel\|^2$，所以 $L<U$ 当且仅当 $b_\parallel\ne0$。若 $L<\eta<U$，由命题 4.3 的两个极限，可以取充分小的正数 $\alpha_-$ 和充分大的 $\alpha_+$，使 $\alpha_-<\alpha_+$ 且
$$
\rho(\alpha_-)<\eta<\rho(\alpha_+).
$$
命题 4.3 保证 $\rho$ 在闭区间 $[\alpha_-,\alpha_+]$ 上连续。介值定理给出一个等式解，严格递增性保证它唯一，也保证 $\rho(\alpha)\le\eta$ 恰好在 $0<\alpha\le\alpha_*$ 时成立。

若 $L<U$ 而预算不在中间，由命题 4.3，每个正参数的残差都严格落在 $L$ 与 $U$ 之间。因此预算不高于 $L$ 时没有可行参数，预算不低于 $U$ 时所有正参数都可行，但两种情形都取不到等号。若 $L=U$，命题 4.3 给出 $\rho(\alpha)=L$，直接与 $\eta$ 比较就得到常值情形的结论。这也包括 $A=0$ 或 $b=0$ 的情况。

预算严格介于两端时，可先选一小一大两个正参数，使预算夹在相应残差之间，再做二分。用精确比较时，中点残差小于预算就移动左端，大于预算就移动右端，等于预算即可停止。有限精度计算可比较残差平方与预算平方；只有符号已经确认才据此移动一端。若精度不足以辨别符号，不把显示出来的相等当作证明。

第 3.3 节的投影差异准则按奇异方向作保留或丢弃的离散选择。对同一个固定左零空间分量，若丢掉的方向含有非零读数分量，无论看投影残差还是总残差，改换截断点时都会跳变，可能跨过给定预算。这里用连续缩小；只要预算严格处在两个相应端点之间，就不会被跳过。

## 4.4 第二路读数留下的残差

**例 4.5（下限可以达到，却不能用正参数达到）。** 取
$$
A=\begin{pmatrix}3&0\\0&0\end{pmatrix},
\qquad b=\begin{pmatrix}12\\3\end{pmatrix}.
$$
求所有向量能达到的最小残差。再分别判断预算为 $3$ 和为 $5$ 时，是否有最大的可行正参数；若有，算出参数和对应的正则解。

**解。** 对 $x=(x_1,x_2)^{\mathsf T}$，残差平方为 $(3x_1-12)^2+9$。取 $x_1=4$ 就能把第一项变成零，故最小残差为 $3$，且与 $x_2$ 无关。这里 $b_\parallel=(12,0)^{\mathsf T}$，$b_\perp=(0,3)^{\mathsf T}$。即使真解就是 $(4,0)^{\mathsf T}$，实际噪声确实只有第二路的 $3$，这份噪声也不能靠改变拟合消去。

由命题 4.2 和式（4.3），
$$
x_\alpha=\begin{pmatrix}36/(9+\alpha)\\0\end{pmatrix},
\qquad
\rho(\alpha)^2=9+\left(\frac{12\alpha}{9+\alpha}\right)^2.
$$
只要 $\alpha>0$，第一路也会留下一份非零残差。所以预算为 $3$ 时，没有可行的正参数；$\rho(\alpha)$ 只是当 $\alpha\downarrow0$ 时趋于 $3$。

预算为 $5$ 时，$3<5<\|b\|=\sqrt{153}$，由定理 4.4 可用等式求最大可行参数。由于 $12\alpha/(9+\alpha)>0$，由 $\rho(\alpha)=5$ 得
$$
\frac{12\alpha}{9+\alpha}=\sqrt{25-9}=4,
\qquad \alpha_*=\frac92.
$$
此时 $x_{\alpha_*}=(8/3,0)^{\mathsf T}$，拟合值为 $(8,0)^{\mathsf T}$。第二路的 $3$ 来自无法拟合的分量，第一路的 $4$ 来自主动缩小。两路正交，所以合起来的残差是 $5$。全部可行正参数为 $0<\alpha\le9/2$。

**例 4.6（非零读数也能给出常值残差）。** 保留例 4.5 的矩阵，改用读数 $b=(0,-4)^{\mathsf T}$。判断残差是否严格递增，以及预算为 $4$ 时能否定出唯一阈值。

**解。** 对任意 $\alpha>0$，目标函数为
$$
J_\alpha(x)=(9+\alpha)x_1^2+\alpha x_2^2+16.
$$
两个平方项的系数都为正，所以唯一的正则解是零向量，残差恒为 $4$。预算为 $4$ 时，每个正参数都恰好用完预算，却没有最大的正参数。这个反例说明，严格递增需要的是 $b_\parallel\ne0$，仅有 $b\ne0$ 还不够。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1**　取 $A=\operatorname{diag}(2,1)$，$b=(5,2)^{\mathsf T}$。写出 $x_\alpha$ 和 $\rho(\alpha)^2$，不展开高次方程，求预算为 $\sqrt{2}$ 时的最大可行正参数及对应的正则解。若预算改为 $0$ 或 $\|b\|$，分别说明可行集合，以及预算等式是否有正解。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2**　设
$$
A=\begin{pmatrix}1&-1\\2&-2\\2&-2\end{pmatrix},
\qquad b=\begin{pmatrix}3\\3\\0\end{pmatrix}.
$$
求 $b_\parallel$ 和 $b_\perp$，并找出达到最小残差的所有向量。再求 $x_\alpha$ 及其在 $\alpha\downarrow0$ 时的极限，证明这个极限是所有最小残差向量中唯一范数最小的一个。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3**　设 $A\in\mathbb R^{m\times n}$，$b=Ax^\dagger+e$，其中 $x^\dagger\in\mathbb R^n$、$e\in\mathbb R^m$，且 $\|e\|\le\delta$。证明 $\|b_\perp\|=\delta$ 当且仅当 $e\perp\operatorname{ran}A$ 且 $\|e\|=\delta$。把预算固定为 $\delta$，说明何时没有可行正参数，何时存在最大的可行正参数，何时所有正参数都可行。不要漏掉 $b_\parallel=0$ 的情形。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4**　设 $A\in\mathbb R^{m\times n}$，$0\ne b\in\operatorname{ran}A$，$0\ne h\perp\operatorname{ran}A$，并取预算 $\|h\|<\eta<\|b\|$。用 $b$ 和 $b+h$ 分别作读数。证明对每个固定的 $\alpha>0$，两组数据给出的正则解相同；但在同一预算 $\eta$ 下，第二组数据得到的唯一阈值更小。第二组数据改用多大的预算，才能恢复第一组的阈值？

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5**　在定理 4.4 的条件下，设 $L<\eta<U$，记 $\sigma_{\min}$ 和 $\sigma_{\max}$ 分别为 $A$ 的最小和最大正奇异值。令 $t=\sqrt{\eta^2-L^2}/\|b_\parallel\|$。证明唯一阈值 $\alpha_*$ 满足
$$
\sigma_{\min}^2\frac{t}{1-t}\le \alpha_*
\le \sigma_{\max}^2\frac{t}{1-t},
$$
并分别说明两侧不等式何时取等号。

</div>
