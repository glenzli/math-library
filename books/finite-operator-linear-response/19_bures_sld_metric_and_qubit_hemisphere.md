# 第十九章　Bures 的局部度量与单量子位半球

第十八章比较两点时允许先调整状态幅度的辅助坐标。若态只改变无穷小，这种调整就在一组垂直方向中选择最省的一个。本章把这个最小化严格地降到线性切问题，得到对称对数导数信息的四分之一，并在二阶密度矩阵中把切向长度和有限距离分别画到同一个半球上。两种读数在切向上吻合，但隔开一段有限角度后，最短弧长不再等于幅度的直线差。

## 19.1 只改变辅助坐标的切方向

固定严格正定、迹为一的密度矩阵 $\rho$。设 $t\mapsto\rho_t$ 在 $t=0$ 可微，$\rho_0=\rho$、$\dot\rho_0=X=X^*$、$\operatorname{Tr}X=0$。写 $W=\sqrt\rho$。若一条可微幅度满足 $W_tW_t^*=\rho_t$ 且 $W_0=W$，则其切向量 $V=\dot W_0$ 满足
$$
V W+W V^*=X.
\tag{19.1}
$$
若 $V_1,V_2$ 都满足，令 $D=V_1-V_2$，就有 $D W+W D^*=0$。在两侧分别乘 $W^{-1}$ 可得 $K=W^{-1}D$ 反自伴，即 $K^*=-K$。因此两提升之差为 $W K$，正是幅度右乘 $e^{tK}$ 时产生的纯辅助方向。

**命题 19.1（最小范数切提升）。** 令 $L$ 为[第十四章](14_symmetric_logarithmic_derivative_and_optimal_measurement.md)的对称对数导数，即 $(L\rho+\rho L)/2=X$、$L=L^*$。则
$$
V_0=\tfrac12 L W
$$
是（19.1）唯一的最小 Hilbert–Schmidt 范数解，并且
$$
\lVert V_0\rVert_{\rm HS}^2=\tfrac14\operatorname{Tr}(\rho L^2).
\tag{19.2}
$$

**证明。** 代入可验证（19.1）。所有其他解与它相差 $WK$，其中 $K^*=-K$。对实 Hilbert–Schmidt 内积，
$$
\operatorname{Re}\operatorname{Tr}(V_0^*W K)=\tfrac12\operatorname{Re}\operatorname{Tr}(W L W K)=0
$$
因为 $WLW$ 自伴，和反自伴 $K$ 相乘的迹是纯虚数。故任一候选的平方范数是 $\lVert V_0\rVert_{\rm HS}^2+\lVert WK\rVert_{\rm HS}^2$，且 $W$ 可逆使只有 $K=0$ 时才取等。最后用迹的循环性算 $V_0$ 的平方范数即得（19.2）。

## 19.2 切问题确实给出距离的二次项

**定理 19.2（Bures–SLD 关系）。** 设 $\rho,X,\rho_t$ 如上。若 $p_i>0$ 为 $\rho$ 的特征值，则
$$
g_{\rm B,\rho}(X,X)
:=\lim_{t\to0}\frac{d_{\rm B}(\rho,\rho_t)^2}{t^2}
=\tfrac14\mathcal I_\rho(X)
=\tfrac12\sum_{i,j}\frac{|X_{ij}|^2}{p_i+p_j},
\tag{19.3}
$$
其中 $X_{ij}$ 在 $\rho$ 的正交特征基中计算，$\mathcal I_\rho$ 取第十四章的 SLD 信息规范。

**证明。** 首先正平方根 $\sqrt{\rho_t}$ 在基点可微：把正定自伴矩阵平方，导数为 $A\mapsto WA+AW$，在 $W$ 的特征基上各矩阵元乘一个严格正的特征值和，因此导数可逆，局部反函数就是正平方根。记 $\sqrt{\rho_t}=W+tA+o(t)$，则 $A$ 满足（19.1），故 $V_0-A=WK$ 对某个反自伴 $K$。构造可行幅度 $\sqrt{\rho_t}\,e^{tK}$，得到 $W+tV_0+o(t)$，所以
$$
\limsup_{t\to0}d_{\rm B}(\rho,\rho_t)/|t|\le\lVert V_0\rVert_{\rm HS}.
$$
反向地，对每个非零 $t$ 取一个最优幅度 $\widetilde W_t$，即 $\lVert\widetilde W_t-W\rVert_{\rm HS}=d_{\rm B}(\rho,\rho_t)$。由上界，$V_t=(\widetilde W_t-W)/t$ 有界。在决定下极限的子列上可再取一条收敛子列，设其极限为 $V$。展开 $\widetilde W_t\widetilde W_t^*=\rho_t$ 再除以 $t$，所得等式
$$
V_t W+W V_t^*+tV_tV_t^*=\frac{\rho_t-\rho}{t}
$$
在子列上给（19.1）。故 $\lVert V\rVert_{\rm HS}\ge\lVert V_0\rVert_{\rm HS}$，这说明下极限也不小于该值。两界一致，平方并用（19.2）；最后将 $L_{ij}=2X_{ij}/(p_i+p_j)$ 代入第十四章的信息公式即得（19.3）。

四分之一来自平方根幅度的度量约定。它与最优单方向测量的关系可参见 [Braunstein 和 Caves 的原始研究](https://doi.org/10.1103/PhysRevLett.72.3439)。这里证明了实际有限距离的二次极限，而不只是给一条随手选的幅度路径定义长度。

## 19.3 一个半球，两个不同的距离读数

对 Bloch 向量 $|r|\le1$，定义单位向量
$$
q(r)=\bigl(\sqrt{1-|r|^2},\,r\bigr)\in S^3.
$$
记 $\Theta(r,s)=\arccos(q(r)\cdot q(s))\in[0,\pi]$。这个半球坐标的第一分量非负；内点对应满秩态。

**命题 19.3（半球的弦读数与路径长度）。** 第十八章的有限距离和满秩 Bloch 球中的路径长度距离分别为
$$
d_{\rm B}(r,s)=2\sin(\Theta(r,s)/4),\qquad
\operatorname{dist}_{g_{\rm B}}(r,s)=\tfrac12\Theta(r,s)\quad(|r|,|s|<1).
\tag{19.4}
$$
切向线元可写为
$$
ds_{\rm B}^2
=\frac14\left(|dr|^2+\frac{(r\cdot dr)^2}{1-|r|^2}\right).
\tag{19.5}
$$

**证明。** 由第十八章（18.2）有 $f^2=(1+\cos\Theta)/2$，而 $f\ge0$、$\Theta\in[0,\pi]$，所以 $f=\cos(\Theta/2)$。代入（18.1）并开平方得到（19.4）的第一式。沿内点的可微曲线，$\Theta$ 的一阶大小等于 $q$ 的球面切变位长度，因为 $|q(r)-q(s)|=2\sin(\Theta/2)$；第一式的一阶行为便是该长度的一半。又有 $d q=(-r\cdot dr/\sqrt{1-|r|^2},dr)$，得到（19.5）。

路径长度由圆球标准长度缩小一半。两个半球内点不互为对跖点；连接它们的大圆短弧可以写成两端向量的正的正弦插值，其第一分量沿途仍为正。它在整个单位球上已是最短弧，因此在开上半球中也最短，给出（19.4）的第二式。若两态不同，最后两个距离并不相等，因为 $2\sin(\Theta/4)<\Theta/2$；局部线元一致，不意味着每对点的有限距离等于由线元积分的最短长度。

靠近纯态时，径向坐标中的分母趋向零。有限距离到纯态仍然有意义，但它沿某些曲线只按参数的平方根缩小；在边界直接把零谱值塞进满秩的 SLD 局部推导是不成立的。

## 习题

<div data-mb-exercise="ch19-ex01">

若 $\rho=\operatorname{diag}(p_i)>0$，$X=\operatorname{diag}(x_i)$ 且 $\sum_i x_i=0$，沿 $\rho_t=\rho+tX$ 直接对概率平方根差展开，计算 $g_{\rm B,\rho}(X,X)$，并与 SLD 公式核对。

</div>

<div data-mb-exercise="ch19-ex02">

令 $\rho=\operatorname{diag}(3/4,1/4)$，$H=\sigma_x/2$。计算轨道 $\rho_t=e^{-\mathrm i t H}\rho e^{\mathrm i t H}$ 在 $t=0$ 的切向量和 Bures 线元系数，指出为何仅看两个对角占据数的导数会读成零。

</div>

<div data-mb-exercise="ch19-ex03">

在 $r=(0,0,r_0)$、$0<r_0<1$ 处，分别求单位横向增量和单位径向增量的 Bures 平方长度。说明何时两值接近，以及哪个方向的代价在趋近边界时发散。

</div>

<div data-mb-exercise="ch19-ex04">

从最大混合态 $r=0$ 移到 $s=(0,0,3/5)$。分别计算有限 Bures 距离与满秩球内的最短路径长度，并说明大圆短弧投回 Bloch 坐标后是哪条路径。

</div>

<div data-mb-exercise="ch19-ex05">

令 $r_t=(0,0,1-t)$，$t\ge0$ 很小。从式（18.2）求 $r_0$ 到 $r_t$ 的有限 Bures 距离平方首项，并判断 $d_{\rm B}(r_0,r_t)/t$ 是否有有限极限。

</div>
