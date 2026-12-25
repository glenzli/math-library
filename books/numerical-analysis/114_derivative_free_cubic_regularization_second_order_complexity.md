# 第一百一十四章 无导数三次正则化的二阶容差与评价复杂度

第107、108章的三次正则化使用真实梯度和 Hessian。第113章已给出仅靠函数值的两类误差证书，且能用同一半径满足梯度二阶、Hessian 一阶的配套容差。本章把它们组成一个可认证的非凸优化算法，在允许按目标容差调节评价精度的条件下，保持经典三次正则化的外层次数阶，同时明确无导数评价次数及固定噪声的限制。

## 114.1 算法与全局模型证书

设 $f:\mathbb R^d\to\mathbb R$ 二阶连续可微、$f_{\inf}=\inf_x f(x)>-\infty$，Hessian 的全局 Lipschitz 常数为 $L_H\ge0$。给定一阶容差 $\varepsilon_g>0$、二阶容差 $\varepsilon_H>0$，令
$$
\delta=\min\{\sqrt{\varepsilon_g},\varepsilon_H,1\}>0 .
$$
本算法实际求点满足 $\|\nabla f\|\le\delta^2$、$\lambda_{\min}(\nabla^2 f)\ge-\delta$，因而达到原先给定的两个容差。选择固定 $M\ge\max\{1,L_H\}$，以及正数
$$
c=\frac1{2(1+M+L_H)},\qquad
\eta=\min\{1/8,\ M c^2/96,\ M c/48\}.
$$
在每个当前点 $x_k$ 用第113章的对称差分构造 $g_k,H_k$，选择该章的半径与噪声预算（将其 $\varepsilon$ 取为 $\delta^2$），故
$$
\|g_k-\nabla f(x_k)\|\le\eta\delta^2,\qquad
\|H_k-\nabla^2 f(x_k)\|\le\eta\delta .
$$
令 $p_k$ 为模型的一个全局最小步
$$
m_k(p)=g_k^T p+\tfrac12p^T H_k p+\frac M6\|p\|^3 .
$$
这里 $g_k$ 及实对称矩阵 $H_k$ 仅由函数值获得。模型强制增长且连续，存在全局最小点。沿用第107章（其正则化系数 $\sigma=M/2$），记 $r_k=\|p_k\|$，全局证书为
$$
(H_k+\tfrac M2 r_k I)p_k=-g_k,\quad H_k+\tfrac M2 r_k I\succeq0 .
$$
特别当 $r_k=0$，有 $g_k=0,H_k\succeq0$。本章为分析外层复杂度，假设子问题被精确求至全局证书；求解只涉及已估计的数值矩阵与向量，不额外调用目标函数。若数值子问题带残差，需将其量化并纳入下文误差不等式，不能把任意模型驻点当作全局步。

计算后，若 $r_k\le c\delta$，返回 $x_k+p_k$ 并停机；否则更新 $x_{k+1}=x_k+p_k$ 并继续。该算法未使用真实导数，也不需要通过带噪目标差来判定是否接受大步：以下解析证书将保证所有继续迭代的大步真实下降。

## 114.2 大步的严格真实下降

简记当前点 $x$、模型步 $p$、长度 $r$、估计为 $g,H$。由模型驻点关系，
$$
-m(p)=\tfrac12p^T(H+\tfrac M2r I)p+\frac M{12}r^3\ge\frac M{12}r^3.
$$
这个不等式来自半正定全局证书。Taylor 公式给真实增量
$$
f(x+p)-f(x)\le\nabla f(x)^T p+\tfrac12 p^T\nabla^2 f(x)p+\tfrac{L_H}{6}r^3 .
$$
代入两个估计误差及模型，并用 $M\ge L_H$，
$$
f(x+p)-f(x)\le m(p)+\eta\delta^2r+\frac{\eta\delta}{2}r^2 .
$$
若 $r>c\delta$，则 $\delta^2r<r^3/c^2$、$\delta r^2<r^3/c$，故依 $\eta$ 的选取，
$$
\eta\delta^2r+\frac{\eta\delta}{2}r^2
\le\left(\frac{\eta}{c^2}+\frac{\eta}{2c}\right)r^3
\le\frac M{48}r^3.
$$
因此任一继续迭代的大步满足
$$
\boxed{f(x)-f(x+p)\ge\frac M{16}r^3>\frac{M c^3}{16}\delta^3.}
$$
这是真实函数值而不是带噪函数值之间的减少。虽然计算过程中不一定知道真实目标差，算法仍有严格的下降保证。若模型很小甚至为零，不使用上述大步误差除法，转入下一节的终止证书。

## 114.3 小步证书同时保证两类驻点条件

梯度 Taylor 余项为
$$
\|\nabla f(x+p)-\nabla f(x)-\nabla^2f(x)p\|\le\frac{L_H}{2}r^2 .
$$
由 $g+Hp=-(M/2)rp$，三角不等式得到
$$
\|\nabla f(x+p)\|\le\eta\delta^2+\eta\delta r+\frac{M+L_H}{2}r^2 .
$$
同样，全局证书 $H\succeq-(M/2)rI$ 与 Hessian Lipschitz 条件及估计误差合并，
$$
\lambda_{\min}(\nabla^2f(x+p))\ge-\eta\delta-(M/2+L_H)r.
$$
当 $r\le c\delta$，两式右侧分别为 $\delta^2$ 乘 $\eta+\eta c+(M+L_H)c^2/2$，以及负 $\delta$ 乘 $\eta+(M/2+L_H)c$。记 $S=M+L_H$，$c=1/(2(1+S))\le1/2$，$\eta\le1/8$，则
$$
\eta+\eta c+\frac S2 c^2\le\frac18+\frac1{16}+\frac18<1,\qquad
\eta+(M/2+L_H)c\le\frac18+\frac S{2(1+S)}<1.
$$
故返回点一定满足
$$
\boxed{\|\nabla f(x+p)\|\le\delta^2\le\varepsilon_g,\quad
\lambda_{\min}(\nabla^2 f(x+p))\ge-\delta\ge-\varepsilon_H.}
$$
这些是新点的真实导数证书，不需要再对返回点进行无导数估计。特别当 $r=0$，条件也自动成立；在带噪情形不能据此宣称它恰是零梯度、Hessian 半正定的精确驻点，只能保证规定容差。

## 114.4 外层次数、总评价次数与噪声缩放

设 $B=f(x_0)-f_{\inf}\ge0$。若连续进行了 $J$ 次大步，每步下降严格大于 $M c^3\delta^3/16$。由有下界，
$$
J\le\frac{16B}{M c^3\delta^3}.
$$
因此不可能无限进行大步，至多再作一次模型计算即能停机，外层模型次数上界为
$$
1+\left\lfloor\frac{16B}{M c^3\delta^3}\right\rfloor .
$$
若在当前点需构造完整的 $g_k,H_k$，第113章采用复用评价的对称模板每次需 $2d^2+1$ 个函数值。因而总函数评价数有明确上界
$$
\boxed{(2d^2+1)\left(1+\left\lfloor\frac{16B}{M c^3\delta^3}\right\rfloor\right).}
$$
常数依赖 Hessian Lipschitz 常数、正则化系数和初始目标差，与目标容差无关。对于小容差，
$$
\delta^{-3}=\max\{\varepsilon_g^{-3/2},\varepsilon_H^{-3},1\}.
$$
可见外层迭代阶保持了真实导数三次法的经典一阶/二阶复杂度。这里的评价次数不是总浮点运算复杂度，求完整 Hessian、求三次模型全局解所涉及的内层线性代数成本不能忽略，尤其大维数场景可另研究结构化或矩阵–向量产品方法。

为使每次估计达所需精度，取第113章构造 $h=a\delta,\ \nu\le b\delta^3$，$a,b$ 由 $d,L_H,\eta$ 等固定参数决定。因而一阶单容差 $\varepsilon_g$ 相配的二阶容差为 $\sqrt{\varepsilon_g}$ 时，要求函数评价绝对误差达到 $O(\varepsilon_g^{3/2})$。若由一个固定 oracle 给出误差仅知 $\nu>0$，只能在 $\nu\le b\delta^3$ 的容差范围内使用本证明；第113章在指定点导数估计上给出噪声幂下界，说明该要求并非仅来自随意缩小步长的操作。但这不证明所有优化算法都只能达到同样的噪声地板，因为全局问题还可能有额外结构。

## 114.5 简单二次核对与误差模型的边界

若 $f(x)=q x^2/2,\ q>0$，无噪声，一维对称差分精确恢复 $g=qx,\ H=q$，任意 $h>0$ 均成立。以 $x>0$ 为例，步必朝负方向，设长度 $r$, 则 $(q+Mr/2)r=qx$。解为
$$
r=\frac{\sqrt{q^2+2Mqx}-q}{M},\qquad 0<r<x.
$$
平方根关系使 $q(x-r)=Mr^2/2$，恰与小步新点梯度证书中 $L_H=\eta=0$ 的部分一致。若函数值有误差，则近似梯度和 Hessian 可能给反向或过小的步，但本章的误差预算和容差逻辑仍使其在大步时下降，在小步时获得真实容差。这展示为何只检查估计梯度为零是不够的：二阶残差、负曲率以及估计误差的尺度都需要被同一个停止条件处理。

## 习题

<div data-mb-exercise="ch114-ex01">

写出三次模型的全局证书，推导仅用估计导数时的大步真实下降与 $M r^3/16$ 常数。

</div>
<div data-mb-exercise="ch114-ex02">

证明真实新点梯度和最小 Hessian 本征值的误差界，验证 $r\le c\delta$ 的终止证书（包括 $r=0$）。

</div>
<div data-mb-exercise="ch114-ex03">

给出模型次数、函数评价数的明确上界，并解释独立的两个导数容差如何进入复杂度。

</div>
<div data-mb-exercise="ch114-ex04">

把第113章的函数值误差预算代入本算法，分别核对半径和噪声的幂次，区分自适应评价精度与固定精度。

</div>
<div data-mb-exercise="ch114-ex05">

对一维无噪二次函数求精确三次模型步长及返回点的梯度；说明为何仅凭估计梯度零不足以作为一般非凸问题的终止条件。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十四章)
