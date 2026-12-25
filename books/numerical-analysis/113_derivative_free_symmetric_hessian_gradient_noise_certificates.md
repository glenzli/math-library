# 第一百一十三章 无导数对称差分的梯度、Hessian 与噪声证书

前两章通过单纯形插值估计梯度并控制临界性半径。要识别非凸函数的负曲率，还需估计 Hessian。对称差分使用更多函数值，却因奇偶抵消得到二阶梯度精度及可认证的 Hessian 精度。本章从 Lipschitz Hessian 假设推导误差和噪声预算，并通过无法区分的函数证明两个精度幂次的信息论必要性。

## 113.1 对称差分与评价账本

设 $f:\mathbb R^d\to\mathbb R$ 为 $C^2$，Hessian 满足全局 Lipschitz 条件
$$
\|\nabla^2 f(x)-\nabla^2 f(y)\|\le L_H\|x-y\|,
$$
向量取 Euclidean 范数、矩阵取相应算子范数。函数值只能以 $\widetilde f(z)=f(z)+e(z)$ 取得，其中每次评价误差独立与否不作假定，只要求 $|e(z)|\le\nu$。以下所有估计因此对确定性最坏噪声有效。取半径 $h>0$，以标准正交基 $e_i$ 定义
$$
g_i=\frac{\widetilde f(x+he_i)-\widetilde f(x-he_i)}{2h},
\qquad
H_{ii}=\frac{\widetilde f(x+he_i)-2\widetilde f(x)+\widetilde f(x-he_i)}{h^2}.
$$
对 $i<j$ 令
$$
H_{ij}=H_{ji}=\frac{1}{4h^2}
\sum_{\sigma,\tau\in\{-1,1\}}\sigma\tau\,\widetilde f(x+\sigma he_i+\tau he_j).
$$
共有一个中心点、$2d$ 个轴方向点及 $4\binom d2$ 个双坐标点；若各点值复用，单次梯度与完整对称 Hessian 估计共需 $2d^2+1$ 次函数评价。所有点距 $x$ 至多 $\sqrt2h$，所以如只知道局部 Lipschitz Hessian 条件，也需该邻域确实被覆盖。本章采用全局条件以免额外的搜索域可行性问题。

## 113.2 梯度的二阶消去

暂使用真实函数值，沿 $i$ 轴有
$$
\frac{f(x+he_i)-f(x-he_i)}{2h}=\frac1{2h}\int_{-h}^h\partial_i f(x+te_i)dt .
$$
Taylor 积分余项给 $\partial_if(x+te_i)=\partial_if(x)+t\partial_{ii}f(x)+R_i(t)$，且 $|R_i(t)|\le L_H t^2/2$（当 $t$ 为负时反向积分所得同样界）。对称区间中线性项平均为零，故真实差分误差至多
$$
\frac{1}{2h}\int_{-h}^h \frac{L_H t^2}{2}dt=\frac{L_H h^2}{6}.
$$
两个噪声项的相对符号可能最不利，差分误差再至多 $\nu/h$。因此分量误差有统一界，Euclidean 范数满足
$$
\boxed{\|g-\nabla f(x)\|\le\sqrt d\left(\frac{L_H h^2}6+\frac{\nu}{h}\right).}
$$
与单边差分的 $O(h)$ 截断误差不同，这里二阶精度来自 Hessian 的局部线性项被准确抵消，不需要假定三阶导数可连续存在。

## 113.3 Hessian 的轴向与混合差分

对角二阶差分的真实值是三角核加权平均：
$$
\frac{f(x+he_i)-2f(x)+f(x-he_i)}{h^2}
=\int_{-h}^h\frac{h-|t|}{h^2}\partial_{ii} f(x+te_i)dt .
$$
这由连续两次一元积分得到；权非负且积分为一。相对中心值的误差不超过
$$
L_H\int_{-h}^h\frac{h-|t|}{h^2}|t|dt=\frac{L_H h}3.
$$
噪声项的绝对系数相加为 $4/h^2$，故对角分量误差至多 $L_H h/3+4\nu/h^2$。

同样，混合差分的真实值是二变量矩形平均：设 $i\ne j$，
$$
\frac{\sum_{\sigma,\tau}\sigma\tau f(x+\sigma he_i+\tau he_j)}{4h^2}
=\frac{1}{4h^2}\int_{-h}^h\int_{-h}^h
\partial_{ij}f(x+te_i+ue_j)\,du\,dt .
$$
每个被积点到中心距离至多 $\sqrt2h$，所以截断误差至多 $\sqrt2 L_H h$，噪声至多 $\nu/h^2$。对称化矩阵所有分量均受 $\sqrt2 L_H h+4\nu/h^2$ 控制。用算子范数不超过 Frobenius 范数（平方和的平方根），得
$$
\boxed{\|H-\nabla^2 f(x)\|\le d\left(\sqrt2 L_H h+\frac{4\nu}{h^2}\right).}
$$
若只需 Hessian 的最小本征值，Weyl 变分公式 $\lambda_{\min}(A)=\min_{\|v\|=1}v^TAv$ 给
$$
|\lambda_{\min}(H)-\lambda_{\min}(\nabla^2 f(x))|\le\|H-\nabla^2 f(x)\|.
$$
如果 $H$ 的某单位向量方向满足 $v^T H v<-\eta$，且 Hessian 误差至多 $\eta$，则真实曲率 $v^T\nabla^2 f(x)v<0$。因此这不仅是矩阵近似，也能作为负曲率证书。

## 113.4 同一半径的平衡和精度预算

若 $L_H>0$、$\nu>0$，令 $h=(\nu/L_H)^{1/3}$，两个误差界分别为
$$
\|g-\nabla f(x)\|\le\frac76\sqrt d\, L_H^{1/3}\nu^{2/3},\qquad
\|H-\nabla^2 f(x)\|\le(\sqrt2+4)d\,L_H^{2/3}\nu^{1/3}.
$$
所以同一尺度平衡了梯度的二次截断与一次噪声放大，也平衡 Hessian 的一次截断与二次噪声放大。无噪情况下可直接减小 $h$，但真实浮点误差模型不一定在全部极小尺度上仍具有固定绝对误差界。

更适合优化的预算是指定一阶容差 $\varepsilon>0$ 与配套二阶容差 $\sqrt\varepsilon$。给定系数 $\eta>0$，令 $\overline L=\max\{1,L_H\}$，选
$$
a=\min\left\{1,\sqrt{\frac{3\eta}{\sqrt d\,\overline L}},\frac{\eta}{2\sqrt2d\,\overline L}\right\},
\quad h=a\sqrt\varepsilon,\qquad
\nu\le b\varepsilon^{3/2},\quad
b=\min\left\{\frac{\eta a}{2\sqrt d},\frac{\eta a^2}{8d}\right\}.
$$
代入两误差界，梯度截断项至多 $\eta\varepsilon/2$，噪声项同样；Hessian 截断项至多 $\eta\sqrt\varepsilon/2$，噪声项同样。因此
$$
\|g-\nabla f(x)\|\le\eta\varepsilon,\qquad
\|H-\nabla^2 f(x)\|\le\eta\sqrt\varepsilon.
$$
$a,b$ 与容差无关，适用于所有 $\varepsilon>0$。若原始 oracle 固定噪声过大，就无法承诺任意小容差，必须提升函数评价精度。这一预算是下一章无导数二阶优化复杂度的输入条件。

## 113.5 一维不可区分函数及最坏精度下界

以上 $\nu^{2/3}$ 与 $\nu^{1/3}$ 是否只是证明策略的损失？设 $d=1$、$L_H>0,\nu>0$，令 $h_*=(\nu/L_H)^{1/3}$。考虑函数
$$
f_\pm(t)=\pm\nu\sin(t/h_*).
$$
它们均全局有界、有 Lipschitz 二阶导数，因其三阶导数绝对值至多 $\nu/h_*^3=L_H$。在每个查询点允许 oracle 返回零，即取评价误差 $-f_\pm(t)$，绝对值至多 $\nu$。任何确定性评价策略所见应答全部相同，故在指定点 $0$ 给出同一梯度估计；但两个真实梯度相距 $2\nu/h_*$。任一共同估计对其中一个的绝对误差至少为
$$
\nu/h_*=L_H^{1/3}\nu^{2/3}.
$$
对于 Hessian，换为 $f_\pm(t)=\pm\nu\cos(t/h_*)$，同样的 oracle 完全无法区分，二阶导数在零点相距 $2\nu/h_*^2$，故最坏误差至少 $L_H^{2/3}\nu^{1/3}$。这些结论对任意有限次甚至任意数量的查询点成立，因为整条实线都允许相同的有界噪声应答。随机估计即使采用相同应答，也至少有一方的期望绝对误差不小于相同的半间隔（对每次随机估计取两个误差之和再取期望）。高维情形可令函数只依赖任一坐标，得到至少同阶的范数估计障碍。

由此在 Lipschitz Hessian 和确定有界噪声的函数类中，这两个噪声幂次确实不可改进；本章并未证明所给维数常数最优，也没有将指定点导数估计的下界直接宣称为任意全局优化算法的完整复杂度下界。

## 习题

<div data-mb-exercise="ch113-ex01">

从函数值对称差分推导梯度的二阶误差及噪声上界，并计算评价点复用后的总次数。

</div>
<div data-mb-exercise="ch113-ex02">

证明对角和混合 Hessian 差分的积分平均公式及矩阵算子范数误差界，导出负曲率证书。

</div>
<div data-mb-exercise="ch113-ex03">

取同一平衡半径 $h$ 推导两类最坏误差的噪声阶，解释为何不能在固定噪声下无限减小半径。

</div>
<div data-mb-exercise="ch113-ex04">

核对 $h=a\sqrt\varepsilon,\ \nu\le b\varepsilon^{3/2}$ 的具体预算，同时得到梯度与 Hessian 的规定误差。

</div>
<div data-mb-exercise="ch113-ex05">

构造一维不可区分函数，证明指定点梯度、Hessian 估计的最坏噪声幂次下界，并讨论随机估计的期望版本。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十三章)
