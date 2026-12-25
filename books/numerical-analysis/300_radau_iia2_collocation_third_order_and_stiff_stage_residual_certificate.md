# 第三百章 Radau IIA2 配点、三阶一致性与刚性阶段残量证书

双阶段 Radau IIA 方法兼有三阶时间精度、代数稳定性和 L 稳定性。但是理论上的稳定性建立在内部阶段正确解出的前提下，实际刚性计算中恰恰是隐式阶段求解可能耗费大量工作。本章从配点原理构造其系数并核对三阶 Taylor 条件，再利用加权强单调结构给出与刚性 Lipschitz 尺度无关的阶段残量误差证书。

## 300.1 配点系数与刚性精确性

令归一化时间 $\tau=(t-t_n)/h$，取两个 Radau 节点 $c_1=1/3,c_2=1$。希望在 $[0,1]$ 上得到一个二次时间多项式 $p(\tau)$；令 $p(0)=y$，并要求 $p'(c_i)=h f(p(c_i))$。由于 $p'$ 为一次多项式，可用两个节点的 Lagrange 基

$$
\ell_1(\tau)=\frac32(1-\tau),\qquad
\ell_2(\tau)=\frac32\tau-\frac12
$$

表示 $p'(\tau)=h\sum_j\ell_j(\tau)f(Y_j)$，其中 $Y_i=p(c_i)$。积分从0到 $c_i$ 得阶段方程，再积分到1得末值：

$$
a_{ij}=\int_0^{c_i}\ell_j(\tau)\,\mathrm d\tau,\qquad
b_j=\int_0^1\ell_j(\tau)\,\mathrm d\tau.
$$

直接计算得到第299章的 $\mathcal A_R$ 与 $b_R$。特别地，末节点 $c_2=1$，故 $a_{2j}=b_j$，步末解就是 $Y_2$。此性质称为刚性精确性（stiff accuracy），意味着准确的最后一个内部阶段直接作为时间步输出，不再需要一个不同的额外加权状态。这不是说所有刚性方程都精确无误，而是一种明确的 Runge–Kutta 系数结构。

## 300.2 一般自治 Runge–Kutta 的三阶 Taylor 匹配

设 $F=f(y)$、$J=f'(y)$、$H=f''(y)$，并令 $c_i=\sum_j a_{ij}$。若 $f$ 在当前状态邻域充分光滑、阶段取靠近初值的解分支，则 $Y_i=y+O(h)$。依次将阶段式作 Taylor 展开，得到

$$
Y_i-y=hc_i F+h^2(\mathcal A c)_i JF+O(h^3).
$$

因此

$$
f(Y_i)=F+hc_i JF+h^2
\left[(\mathcal A c)_i J^2F+\tfrac12c_i^2H[F,F]\right]+O(h^3).
$$

代入末值公式，比较精确流的三阶展开

$$
y(t+h)=y+hF+\tfrac12h^2JF+\tfrac16h^3(J^2F+H[F,F])+O(h^4),
$$

得到一组充分的三阶匹配条件：

$$
b^\mathsf T\mathbf 1=1,\qquad b^\mathsf Tc=1/2,\qquad
b^\mathsf T(c\odot c)=1/3,\qquad b^\mathsf T\mathcal A c=1/6.
$$

前两式分别对应常数和一次变化，后三阶项必须分别匹配 $H[F,F]$ 与 $J^2F$ 的贡献。仅检验线性稳定函数的三阶展开无法检查后一类与 Hessian 有关的非线性条件。

## 300.3 Radau IIA2 的三阶与精确阶段可解性

代入 $b=(3/4,1/4)^\mathsf T$、$c=(1/3,1)^\mathsf T$，有 $b^\mathsf T\mathbf1=1$、$b^\mathsf Tc=1/2$、$b^\mathsf T(c\odot c)=1/3$。另外

$$
\mathcal A_R c=(1/18,1/2)^\mathsf T,\qquad b^\mathsf T\mathcal A_Rc=1/6.
$$

故该法在光滑近初值分支上三阶一致，局部时间缺陷为 $O(h^4)$。如前章证明的代数稳定性适用，精确时间步在耗散问题中距离不增，所以真实参考解的全程局部缺陷可直接相加，得到固定时间范围内的三阶误差预算（仍需局部缺陷有统一常数）。

进一步分析隐式耦合阶段。该法矩阵可逆，

$$
\mathcal A_R^{-1}=
\begin{pmatrix}3/2&1/2\\-9/2&5/2\end{pmatrix}.
$$

令 $D=\operatorname{diag}(3/4,1/4)$，则

$$
H=\tfrac12(D\mathcal A_R^{-1}+\mathcal A_R^{-\mathsf T}D)
=\begin{pmatrix}9/8&-3/8\\-3/8&5/8\end{pmatrix}.
$$

它的最小特征值 $\mu=(7-\sqrt{13})/8>0$。这提供了一个比普通阶段残量映射更有用的加权强单调结构，下面利用它分析阶段求解。

## 300.4 从真实阶段残量得到刚性无关的误差界

在实有限维状态空间中，对任意阶段向量 $Y=(Y_1,Y_2)$，记分量右端向量 $\mathcal F(Y)=(f(Y_1),f(Y_2))$，真实阶段残量为

$$
r(Y)=Y-\mathbf1\otimes y-h(\mathcal A_R\otimes I)\mathcal F(Y).
$$

设真实阶段 $Y_*$ 满足 $r(Y_*)=0$。给定候选 $\widehat Y$，令 $e=\widehat Y-Y_*$、$d=\mathcal F(\widehat Y)-\mathcal F(Y_*)$，则

$$
(D\mathcal A_R^{-1}\otimes I)e-h(D\otimes I)d
=(D\mathcal A_R^{-1}\otimes I)r(\widehat Y).
$$

内积 $e$。第一项的二次型至少为 $\mu\|e\|_2^2$（反对称部分对实内积无贡献）；第二项因为 $D$ 对角正定且每个阶段满足耗散性 $\langle d_i,e_i\rangle\le0$，取负号后非负。因此

$$
\|\widehat Y-Y_*\|_2
\le\frac{\|D\mathcal A_R^{-1}\|_2}{\mu}\|r(\widehat Y)\|_2.
$$

与常见的 $h\|\mathcal A_R\|\operatorname{Lip}(f)<1$ 型压缩映射证明不同，这里不需要时间步乘 Lipschitz 常数小于1。关键假设是全段使用同一个耗散的 $f$ 和实际可认证的真实阶段残量。该估计也能在旧输入相同且有两个阶段解时推出唯一性。

若 $f$ 在有限维全空间连续且耗散，则加权残量映射
$\mathcal G(Y)=(D\mathcal A_R^{-1}\otimes I)r(Y)$
是 $\mu$-强单调的。由
$\langle Y,\mathcal G(Y)\rangle\ge\mu\|Y\|^2-\|Y\|\|\mathcal G(0)\|$，
充分大球面上该内积严格正。利用标准有限维 Brouwer 存在性论证（若球内无零点，则映射 $Y\mapsto-R\mathcal G(Y)/\|\mathcal G(Y)\|$ 将闭球映到自身，而其不动点将位于球面并与上述正性矛盾），可以确保阶段方程存在解。故在全空间连续耗散假设下，不仅有唯一性和残量证书，而且精确阶段对任意正步长良定义。

## 300.5 从阶段容差到全程时间误差

由于 Radau IIA2 的末值就是第二阶段，若实现采用 $\widehat y^+=\widehat Y_2$，其相对于同一输入的精确 Radau 步输出 $y^+=Y_{*,2}$ 的误差不超过整个阶段误差。设 $\Gamma=\|D\mathcal A_R^{-1}\|_2/\mu$，则

$$
\|\widehat y^+-y^+\|\le\Gamma\|r(\widehat Y)\|.
$$

这里可以使用可靠上界来替代矩阵范数，例如计算
$\|D\mathcal A_R^{-1}\|_F=\sqrt{(9/8)^2+(3/8)^2+(-9/8)^2+(5/8)^2}=7/4$。
因此可以取 $\Gamma\le(7/4)/[(7-\sqrt{13})/8]$ 作为显式阶段残量放大常数。

若每个精确 Radau 步具有前章的距离非扩张性，沿多个步长的数值与精确离散轨道比较就可递推

$$
\|\widehat y_N-y_N^{\rm exact\ discrete}\|
\le\|\widehat y_0-y_0\|+
\Gamma\sum_{n=0}^{N-1}\|r_n(\widehat Y_n)\|.
$$

再加上真实连续解对精确 Radau 方法的一步局部缺陷之和，便获得总误差预算。固定步长、固定时间内，若希望在通常三阶截断条件下保持总三阶精度，一个充分做法是使每步真实阶段残量为 $O(h^4)$，初值误差不超过 $O(h^3)$。如果输出改为另外独立求值的加权更新，而非使用候选第二阶段，则候选输出与候选第二阶段之间可能还有额外残量，必须另行计入。不精确计算与刚性解的光滑度问题也都不能由“刚性精确性”这一系数性质自动消除。

## 习题

<div data-mb-exercise="ch300-ex01">

由 Radau 节点 $c_1=1/3,c_2=1$ 与两个 Lagrange 基函数，直接积分求第一个阶段的 $a_{11},a_{12}$，并核对其和为 $c_1$。

</div>

<div data-mb-exercise="ch300-ex02">

利用 $\mathcal A_R,b,c$ 独立计算四个三阶 Taylor 匹配量 $b^\mathsf T\mathbf1,b^\mathsf Tc,b^\mathsf T(c\odot c),b^\mathsf T\mathcal A_Rc$，确认三阶一致性。

</div>

<div data-mb-exercise="ch300-ex03">

计算 $H=\tfrac12(D\mathcal A_R^{-1}+\mathcal A_R^{-\mathsf T}D)$ 的行列式、迹和两个特征值。为什么这一结果允许对阶段残量作与步长 Lipschitz 乘积无关的估计？

</div>

<div data-mb-exercise="ch300-ex04">

假设一轮精确阶段求解已定义，某候选真实阶段残量范数上界为 $10^{-5}$。使用 Frobenius 范数上界和本章强单调常数，求末值误差认证上界。

</div>

<div data-mb-exercise="ch300-ex05">

假设 $f$ 满足全空间连续耗散性，执行100步 Radau IIA2，采用第二候选阶段直接作为每步输出，每步真实阶段残量范数不超过 $10^{-8}$，初值无误差。估计相对于精确离散轨道的累计误差上界。为什么它还不能直接用作相对于真实连续解的精度保证？

</div>

[本章习题解答](SOLUTIONS.md#第三百章)
