# 第四十六章　二维特殊 Lagrange 图经过旋转，为什么非零相位的整域解只能是平面

上一章得到二维梯度图的特殊 Lagrange 方程，指出零相位正好是调和方程。然而在非零相位下，会出现 Hessian 的行列式项，不再直接是线性方程。本章说明这个非线性问题仍可以通过一个几何旋转解决：同时旋转每个复坐标，将相位恰好移到零，再检验旋转后的子流形能否继续写成整域梯度图。如果相位非零，原方程自动给出让坐标变换全局可逆的下界；旋转后的调和势 Hessian 有界，所以最后可用调和函数的 Liouville 定理得到刚性。

## 46.1 二维方程的 Monge–Ampère 分支

设 $u\in C^\infty(\mathbb R^2)$，记 $H=D^2u$、实特征值 $\lambda_1,\lambda_2$，并取实相位

$$
\Theta(H)=\alpha_1+\alpha_2=\theta,\qquad
\alpha_j=\arctan\lambda_j\in(-\pi/2,\pi/2).
\tag{46.1}
$$

因此 $\theta\in(-\pi,\pi)$。若 $\theta<0$，将 $u$ 替换为 $-u$，相位变为 $-\theta$，所以先考虑 $0<\theta<\pi$。由 $\alpha_j<\pi/2$，另一角必须满足 $\alpha_i>\theta-\pi/2$，得

$$
\lambda_i>-\cot\theta,\qquad H+\cot\theta\,I>0.
\tag{46.2}
$$

这一正定性不是额外的凸性假设，而是方程自身强制的分支条件。

利用第 45 章恒等式 $\det(I+iH)=1-\det H+i\operatorname{tr}H$，固定相位 $\theta$ 使 $e^{-i\theta}\det(I+iH)$ 的虚部为零，故

$$
\cos\theta\,\operatorname{tr}H-\sin\theta(1-\det H)=0.
$$

因 $\sin\theta>0$，整理为

$$
\det(H+\cot\theta\,I)=1+\cot^2\theta
=\csc^2\theta.
\tag{46.3}
$$

**命题 46.1。** 对二维实对称 Hessian，当 $0<\theta<\pi$ 时，特殊 Lagrange 方程 $\Theta(H)=\theta$ 等价于 (46.2) 和 (46.3) 同时成立。

**证明。** 必要性已证。反过来 (46.3) 给出上述旋转后行列式的虚部为零，且行列式非零，所以 $\Theta(H)-\theta$ 为 $\pi$ 的整数倍。由于 $\Theta(H)<\pi$ 且 $\theta>0$，候选值 $\theta+\pi$ 及更大的值都被排除。由 (46.2) 的正定性与反正切的严格单调性得每个 $\alpha_i>\theta-\pi/2$，故 $\Theta(H)>2\theta-\pi>\theta-\pi$，排除了所有较小候选值。只剩 $\Theta(H)=\theta$。$\square$

特别地，$U=u+\frac12\cot\theta\,|x|^2$ 是严格凸的整域势，且满足常行列式方程 $\det D^2U=\csc^2\theta$。经典二维 Jörgens 定理也会推出此 $U$ 为二次函数。本章不调用该深定理，而直接利用原图的旋转证明本例的刚性。

## 46.2 复旋转后 Hessian 的分式变换

取 $\beta\in\mathbb R$，记 $c=\cos\beta,s=\sin\beta$。作用于 $\mathbb C^n$ 的酉变换 $z\mapsto e^{-i\beta}z$ 将梯度图原坐标 $(x,y=\nabla u(x))$ 改成

$$
\bar x=cx+sy,\qquad \bar y=-sx+cy .
\tag{46.4}
$$

只要 $cI+sH$ 可逆，逆函数定理允许局部用 $\bar x$ 作坐标。旋转后的梯度势可显式取为

$$
\bar u(\bar x)=u(x)+\frac{sc}{2}(|y|^2-|x|^2)-s^2x\cdot y ,
\tag{46.5}
$$

这里右侧以局部逆映射 $x=x(\bar x)$ 代入。验证方式是直接计算

$$
\begin{aligned}
\bar y\cdot d\bar x-y\cdot dx
&=-sc\,x\cdot dx+sc\,y\cdot dy\\
&\quad-s^2(x\cdot dy+y\cdot dx)\\
&=d\left(\tfrac{sc}{2}(|y|^2-|x|^2)-s^2 x\cdot y\right),
\end{aligned}
$$

从而 $\bar y=\nabla_{\bar x}\bar u$。根据链式法则

$$
\bar H=D^2_{\bar x}\bar u=(-sI+cH)(cI+sH)^{-1}.
\tag{46.6}
$$

两个因子都是同一对称矩阵的函数，故可交换并产生对称 Hessian。若某特征角为 $\alpha_i$，且 $\alpha_i-\beta\in(-\pi/2,\pi/2)$，则相应旋转后特征值满足

$$
\bar\lambda_i=\frac{-s+c\lambda_i}{c+s\lambda_i}
=\tan(\alpha_i-\beta).
\tag{46.7}
$$

这一步的角度范围不可省略；一般情况下反正切的主值可能会发生分支跳跃。对于以下的半相位旋转，范围将自动满足。

## 46.3 半相位旋转换来一致凸的坐标与有界 Hessian

仍取二维、$0<\theta<\pi$，令 $\beta=\theta/2\in(0,\pi/2)$。由两角和为 $2\beta$ 可得每个角满足

$$
2\beta-\pi/2<\alpha_i<\pi/2,
\quad\text{即}\quad
-\pi/2+\beta<\alpha_i-\beta<\pi/2-\beta .
\tag{46.8}
$$

因此 (46.7) 给 $|\bar\lambda_i|<\cot\beta$。还须证明旋转后的图确实定义在整个 $\mathbb R^2$ 上；仅有局部可逆不能证明这一点。

旋转第一坐标映射是 $\Phi(x)=cx+s\nabla u(x)$。由 (46.2) 以及 $s>0$，

$$
D\Phi=cI+sH>
(c-s\cot(2\beta))I
=\frac{1}{2c}I.
\tag{46.9}
$$

最后一等式可由 $c\sin(2\beta)-s\cos(2\beta)=\sin\beta$ 直接导出。这给出正的、与 $x$ 无关的下界，不需要预设原 Hessian 有界。

**引理 46.2。** 光滑映射 $\Phi:\mathbb R^n\to\mathbb R^n$ 若导数处处对称，且 $D\Phi\ge\delta I$ 其中 $\delta>0$，则为全局光滑微分同胚。

**证明。** 对任意两点 $x,z$，沿连接线段积分导数，

$$
(\Phi(x)-\Phi(z))\cdot(x-z)
=\int_0^1(x-z)^{\mathsf T}D\Phi(z+t(x-z))(x-z)\,dt
\ge\delta|x-z|^2.
$$

由 Cauchy–Schwarz 不等式，$|\Phi(x)-\Phi(z)|\ge\delta|x-z|$，故单射且逆映射在像上 Lipschitz。导数可逆给开放像。若 $\Phi(x_k)$ 收敛，则上述估计使 $x_k$ 为 Cauchy 序列，故有极限 $x$，连续性给 $\Phi(x)=\lim\Phi(x_k)$。因此像也闭；非空开闭子集只能是整个连通的 $\mathbb R^n$。最后由局部逆函数定理得到全局逆的光滑性。$\square$

对 (46.9) 应用引理，(46.5) 定义整域光滑势 $\bar u$。两个旋转特征角相加为 $\alpha_1+\alpha_2-2\beta=0$，且 (46.8) 说明它们是主值角。故 $\bar u$ 满足零相位方程，即 $\Delta\bar u=0$，同时 $\|D^2\bar u\|_{\mathrm{op}}\le\cot\beta$。

## 46.4 整域刚性与零相位反例

**定理 46.3（二维非零相位 Bernstein 刚性）。** 设 $u:\mathbb R^2\to\mathbb R$ 为光滑函数，实相位 $\Theta(D^2u)$ 为常数 $\theta\in(-\pi,\pi)\setminus\{0\}$。则 $u$ 是至多二次多项式，其梯度图是仿射平面。结论不需要假设原 Hessian 有界。

**证明。** 若相位为负，先对 $u$ 取负，因此可设相位正。按上节半相位旋转得到整域调和势 $\bar u$，其每个 Hessian 分量 $\partial_{ij}\bar u$ 也是调和函数并有界。由有界整域调和函数的 Liouville 定理，各分量皆为常数。于是 $\bar y=\nabla\bar u$ 是仿射映射，旋转后图为仿射平面；逆酉变换保持仿射平面性质，原图亦是仿射平面。原图对第一坐标的投影是双射，所以其梯度必是仿射函数，且线性部分对称，故 $u$ 至多二次。$\square$

该证明在零相位下不能直接使用，因为 $\beta=0$，(46.8) 给不了有限的 Hessian 上界。事实是零相位整域解恰为调和函数，包括非多项式解和高次多项式解。例如 $u(x_1,x_2)=x_1^3-3x_1x_2^2$ 为调和函数，但 Hessian 随坐标线性增长；其梯度图确实为特殊 Lagrange，却不为仿射平面。若额外假设零相位解的 Hessian 有界，同一个 Liouville 论证会恢复二次刚性。

这里关键是维数二：旋转后的零相位方程正好线性化为调和条件。对更高维，尽管同样的酉旋转有 (46.6)，零相位一般不等于调和方程，所以不能照搬定理 46.3 得到无条件的高维 Bernstein 结论。

## 习题

<div data-mb-exercise="ch46-ex01">

**练习 46.1。** 当 $\theta=\pi/2$，写出 (46.2)–(46.3) 的具体形式，并说明为何仅 $\det H=1$ 不足以得到这一正相位。

</div>

<div data-mb-exercise="ch46-ex02">

**练习 46.2。** 验证 (46.5) 的微分等式，并说明整体势公式为何需要选定 $\bar x$ 的单值逆映射。

</div>

<div data-mb-exercise="ch46-ex03">

**练习 46.3。** 令 $H=\operatorname{diag}(2,1/2)$。计算相位，再按半相位旋转求 $\bar H$ 两个特征值，并检查迹与范数界。

</div>

<div data-mb-exercise="ch46-ex04">

**练习 46.4。** 对任意固定正相位 $\theta<\pi$，证明旋转第一坐标的逆映射的全局 Lipschitz 常数不超过 $2\cos(\theta/2)$。

</div>

<div data-mb-exercise="ch46-ex05">

**练习 46.5。** 构造非多项式的零相位整域梯度势，并证明任意零相位、Hessian 有界的整域解必须至多二次。

</div>

[查看本章题解](SOLUTIONS.md#第四十六章)
