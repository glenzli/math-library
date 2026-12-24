# 第十六章　按储能的尺子投影，降阶后才不会凭空生能

平衡截断控制输入输出误差，但有时此处最先要守住的是另一件事：把无源部件换成低维近似，不能让它在没有输入时突然成为能量源。对带正定储能的线性部件，用普通的 Euclid 内积选测试方向并不总是安全。改用储能对应的内积，可以对任意试探子空间保住无源结构。

## 16.1 把无耗交换与真正的耗散分开

设系统有形式
$$
\dot x=(J-R)Qx+Bu,\qquad y=B^TQx+Du,
\qquad J^T=-J,\quad R=R^T\succeq0,\quad Q=Q^T\succ0 .
\tag{16.1}
$$
令 $S=(D+D^T)/2\succeq0$，储能为 $V(x)=x^TQx/2$。由于 $(Qx)^TJ(Qx)=0$，一算得到
$$
\dot V=u^Ty-x^TQRQx-u^TSu .
\tag{16.2}
$$
$J$ 可在状态分量之间交换能量，但不改变总储能；真正耗散由 $R,S$ 给出。这是线性端口 Hamiltonian 结构的一个基本情形，不包含上一章允许的任意状态—输入交叉耗散。

反过来，若一个线性实现满足 $Q\succ0,\ C=B^TQ,\ A^TQ+QA\preceq0$，可以将 $A Q^{-1}$ 按斜对称、对称部分拆开。取 $J=(AQ^{-1}-Q^{-1}A^T)/2$ 和 $R=-(AQ^{-1}+Q^{-1}A^T)/2$，便还原 $A=(J-R)Q$，而 $R\succeq0$ 来自将状态耗散式两边同乘 $Q^{-1}$。

## 16.2 选择试探基以后，让测试方向跟着储能走

取任意满列秩的试探矩阵 $V_r\in\mathbb R^{n\times r}$，用 $x\approx V_r z$。定义
$$
Q_r=V_r^TQ V_r,\qquad W_r=QV_rQ_r^{-1}.
$$
此时 $Q_r\succ0,\ W_r^T V_r=I_r$，并且由 $W_r^T$ 测出的残差零，等价于用 $Q$ 内积对试探空间的每个方向测试。

**定理 16.1（保无源的能量投影）。** 令低维状态方程由残差条件
$$
W_r^T\bigl(V_r\dot z-(J-R)QV_r z-Bu\bigr)=0
$$
确定，输出取 $y_r=B^TQV_r z+Du$。则低维系统仍有（16.1）的形式，具体为
$$
J_r=W_r^T J W_r,\qquad R_r=W_r^T R W_r,\qquad B_r=W_r^TB,
$$
用储能 $z^TQ_r z/2$ 满足同样的（16.2）。

**证明。** 由 $QV_r=W_rQ_r$ 与 $W_r^TV_r=I_r$，残差条件变为 $\dot z=(J_r-R_r)Q_r z+B_r u$，输出为 $B_r^TQ_r z+Du$。两次合同变换保持斜对称性与半正定性，$Q_r$ 正定，故可直接套用（16.2）。这里保证的是无源性，尚未给模型误差一个像平衡截断那样的界。

## 16.3 无源不一定严格稳定

若 $R\succ0$，因 $W_r$ 满列秩而有 $R_r\succ0$；令 $\nu$ 为 $Q_r^{1/2}R_r Q_r^{1/2}$ 的最小特征值，零输入时（16.2）给 $\dot V_{\rm red}\le-2\nu V_{\rm red}$。所以该类耗散严格的模型投影后仍指数稳定。若 $R$ 只有半正定，则必须核对无耗散子空间中是否留下自己的振荡。

**命题 16.2（半正定耗散的稳定性检查）。** 设 $\mathcal J=Q_r^{1/2}J_rQ_r^{1/2}$、$\mathcal R=Q_r^{1/2}R_rQ_r^{1/2}$。低维零输入系统指数稳定，当且仅当 $\ker\mathcal R$ 不含 $\mathcal J$ 的非零复特征向量。

**证明。** 低维状态矩阵相似于 $\mathcal J-\mathcal R$。其特征对 $(z,\lambda)$ 满足 $\operatorname{Re}\lambda\,\|z\|^2=-z^*\mathcal R z$，因为 $\mathcal J$ 斜 Hermitian。因此所有根实部不正；凡实部为零的根，其特征向量必在 $\ker\mathcal R$，此时特征方程只剩 $\mathcal Jz=\lambda z$。反过来，核中的任一 $\mathcal J$ 特征向量也给系统一个纯虚特征值（包括零）。排除它们等价于所有实部严格为负。

简单的反例是 $Q=I_2,\ J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\ R=\operatorname{diag}(0,1)$。原系统的两个特征值是 $s^2+s+1$ 的根，均在左半平面；缩到第一坐标后 $J_r=R_r=0$，保住了无源性，却不再有动力学衰减。原本经第二分量传走的耗散被截断了。

## 习题

<div data-mb-exercise="ch16-ex01">

**习题 16.1。** 对 $Q=\operatorname{diag}(2,3,4)$、$J=0$、$R=I$，取一维试探向量 $V_r=(1,1,0)^T$。求 $Q_r,W_r,R_r$ 与低维状态系数，并核对能量衰减率。

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2。** 对正文末尾的反例，取 $B=(1,0)^T,D=0$。求原系统与低维系统的传递函数；解释低维积分器为何无源但不是稳定的近似。

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3。** 取 $Q=\operatorname{diag}(1,4),R=I$、$J=\begin{pmatrix}0&3\\-3&0\end{pmatrix}$，令 $V_r=(1,1)^T/\sqrt2$。比较用 $W_r=V_r$ 的普通投影与用能量测试方向的投影，分别求低维状态系数。

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4。** 对任意可逆 $r\times r$ 矩阵 $T$，将试探基换成 $V_rT$。求新的 $Q_r,W_r$ 和状态矩阵，并证明传递函数不随该基底改变。

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5。** 若原、低维状态矩阵都可逆，且 $\operatorname{im}(A^{-1}B)\subseteq\operatorname{im}V_r$，证明低维系统的零频增益与原来相同。为什么这并不声称其他频率的误差也为零？

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
