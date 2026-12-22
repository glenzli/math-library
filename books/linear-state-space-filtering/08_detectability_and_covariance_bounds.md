# 第八章　有些方向看不见，为什么仍能限制误差

两间房只有一支温度计，不能像全观测那样逐个压住预测误差。看不见的变化若很快自行衰减，迟到的读数甚至不必把它还原；但看不见的变化若持续累积，观测再精确也无法告诉我们它累加了多少。本章不先硬解 Riccati 方程，而是造一个用固定比例吸收读数的简单预测器。只要它把误差传播放到了稳定范围，它的协方差就能给最佳预测作上界。反过来，一个完全藏在读数外而且不断被噪声推着走的方向，会给误差作下界。

## 8.1 让预测器只使用已经获得的读数

考虑
$$
x_{k+1}=A x_k+w_{k+1},\qquad y_k=H x_k+v_k ,
$$
其中 $A\in\mathbb R^{d\times d}$、$H\in\mathbb R^{m\times d}$。过程噪声 $w$ 和观测噪声 $v$ 在各时刻相互独立，为零均值高斯，协方差分别为 $Q\succ0$、$R\succ0$，并独立于高斯初始状态。记 $X_k$ 为利用 $y_0,\ldots,y_{k-1}$ 预测 $x_k$ 的协方差；这是读本次观测前的方差，与[第六章](06_full_observation_matrix_riccati.md)的阶段一致。

对任意固定 $L\in\mathbb R^{d\times m}$ 定义预测递推
$$
\widehat x_{k+1}=A\widehat x_k+L(y_k-H\widehat x_k).
$$
预测误差 $e_k=x_k-\widehat x_k$ 满足
$$
e_{k+1}=(A-LH)e_k+w_{k+1}-Lv_k.
$$
因此令 $B_L=A-LH$、$G_L=Q+LRL^\top$，固定增益的协方差图为
$$
\Omega_L(X)=B_L X B_L^\top+G_L.
$$
误差 $e_k$ 只依赖初始状态及较早观测和过程噪声，与 $w_{k+1},v_k$ 独立，协方差公式中没有相应的交叉项。

## 8.2 最优递推永远不比一个好用的固定增益差

设 $S_X=HXH^\top+R$、$L_X=AXH^\top S_X^{-1}$。用[第二章](02_gaussian_conditioning_and_matrix_kalman_filter.md)的高斯条件化，最优预测协方差满足 $X_{k+1}=\Phi(X_k)$，其中
$$
\Phi(X)=Q+AXA^\top-AXH^\top S_X^{-1}HXA^\top,\qquad X\succeq0.
$$

**命题 8.1（同时对所有方向的最小误差）。** 对任意 $L$，
$$
\Omega_L(X)-\Phi(X)=(L-L_X) S_X(L-L_X)^\top\succeq0 .
$$
所以 $\Phi$ 保序且连续，在半正定锥上满足 $\Phi(X)\succeq Q$。

**证明。** 展开 $\Omega_L(X)$，关于 $L$ 的二次项是 $LS_XL^\top$，一次项是 $-L HXA^\top-AXH^\top L^\top$。用 $L_XS_X=AXH^\top$ 配方即得恒等式。特别地，$\Phi(X)=\Omega_{L_X}(X)\succeq Q$。若 $X\preceq Y$，取 $Y$ 的最优增益，有
$$
\Phi(X)\preceq\Omega_{L_Y}(X)\preceq\Omega_{L_Y}(Y)=\Phi(Y).
$$
这里第二步是合同变换的保序性。$S_X\succeq R\succ0$，公式中始终能连续取逆。 $\square$

## 8.3 可检测，就是存在一个让预测误差稳定的增益

本书称 $(A,H)$ **可检测**，如果存在 $L$ 使 $B_L=A-LH$ 为 Schur 稳定矩阵，即它的所有特征值模都严格小于 $1$。这是关于误差传播而非原状态传播的条件，不要求 $A$ 自己稳定。给出一个这样的 $L$ 就是一份可直接检验的证据。

**命题 8.2（由固定预测器得到有界上解）。** 若 $(A,H)$ 可检测，任选一个见证 $L$，令
$$
U=\sum_{j=0}^{\infty} B_L^jG_L(B_L^\top)^j.
$$
则 $U\succeq Q\succ0$，且对一切 $c\ge1$ 有
$$
\Phi(cU)\preceq cU-(c-1)G_L\preceq cU.
$$
因此任意有限 $X_0\succeq0$ 出发的预测协方差都有某个共同上界 $cU$。

**证明。** Schur 稳定性给 $\|B_L^j\|\le C r^j$ 对某个 $r<1$，可通过 Jordan 形式看出：任一多项式因子都被稍大于谱半径的几何因子吸收。级数因而收敛，第一项为 $G_L\succeq Q$，后续项半正定。把首项与尾和拆开得 $U=B_LUB_L^\top+G_L$。命题 8.1 给 $\Phi(cU)\preceq\Omega_L(cU)=cU-(c-1)G_L$。因 $U\succ0$，可以取足够大的 $c$ 使 $X_0\preceq cU$，再用保序性归纳。 $\square$

**例 8.3（读不到，但自己会衰减）。** 对 $A=\operatorname{diag}(3/2,1/2)$、$H=(1,0)$，取 $L=(3/2,0)^\top$，则 $B_L=\operatorname{diag}(0,1/2)$。没有任何读数直接区分第二个初始坐标，但那个方向会自行衰减。所以二阶系统不是完全可观测的，却是可检测的。

## 8.4 看不见、也衰减不了时，噪声确实会累积

**命题 8.4（实不可见方向的发散下界）。** 若存在实单位向量 $u$ 满足 $Au=\lambda u$、$Hu=0$、$|\lambda|\ge1$，则对任意 $0<\delta\le\lambda_{\min}(Q)$，
$$
X_k\succeq\delta\left(\sum_{j=0}^{k-1}|\lambda|^{2j}\right)uu^\top .
$$
特别地，$u^\top X_ku$ 无界；$\lvert\lambda\rvert=1$ 时也至少线性增长。

**证明。** 可在分布上把每步过程噪声写为 $w_j=\xi_j u+\eta_j$，其中 $\xi_j\sim N(0,\delta)$，$\eta_j$ 的协方差为 $Q-\delta uu^\top\succeq0$，两部分和各时刻都独立。因为 $HA^\ell u=\lambda^\ell Hu=0$，所有观测都看不到 $\xi_j$ 的贡献。$x_k$ 中这部分为 $\sum_{j=1}^k\lambda^{k-j}\xi_j u$，独立于观测和其余状态部分；条件化不能减掉它的协方差。其余部分的条件协方差半正定，故得下界。 $\square$

这个证明处理实特征方向，已经给出有限时间的下界；下一章从固定点出发得到适用于一般实矩阵的可检测性必要条件，不必把复特征方向强行当成一个实坐标。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 在例 8.3 中取 $Q=I_2,R=1$，计算 $G_L$ 和 $U$。若 $X_0=5I_2$，判断 $4U$ 是否可作全过程上界。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 取 $A=\operatorname{diag}(1/2,1)$、$H=(1,0)$、$Q=I_2,R=1$，且 $X_0=0$。给出第二个方向的不确定度增长，并说明任何固定预测增益都无法稳定误差传播。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 取 $A=\bigl(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\bigr)$、$H=(1,0)$。验证 $L=(2,1)^\top$ 是可检测性见证。忽略噪声时，初始值的第二坐标虽没有直接读数，但如何由两个连续读数确定？

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 若 $A=\operatorname{diag}(1/2,1/3)$、$H=0$、$Q=I_2$，取 $L=0$，求 $U$。从 $X_0=0$ 出发，第 $k$ 次递推的两个预测方差各为多少？

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 在命题 8.1 的设定中，若 $X\preceq Y$，证明
$$
(A-L_YH)(Y-X)(A-L_YH)^\top
\preceq \Phi(Y)-\Phi(X)
\preceq (A-L_XH)(Y-X)(A-L_XH)^\top .
$$
给出一个 $X\prec Y$ 却 $\Phi(X)=\Phi(Y)$ 的合法例子。

</div>
