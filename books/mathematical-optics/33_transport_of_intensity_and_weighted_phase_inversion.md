# 第三十三章　只看到明暗时，怎样从焦点前后的变化恢复光的相位

想象一张平整透明片，上面只有折射率的细小起伏。刚出透明片时，光的强度几乎均匀，但有些位置的相位领先、有些滞后；稍微离开这一平面，光会偏向相位梯度的方向，于是本来一样亮的地方出现明暗。只知道一个平面的亮度，无法从中读出这种起伏；若还知道亮度沿传播方向变化的速率，就可在适当的边界条件下反解相位。本章要区分两件事：这个输运方程从哪里来，以及它在有暗区或有绕转时为什么不一定能唯一决定相位。

## 33.1　亮度变化是横向光流的散度

设 $z$ 为传播距离，$x$ 为横向坐标，$\Delta$ 与 $\nabla$ 只对 $x$ 作用。取介质中波数 $\kappa>0$，选择载波 $e^{i\kappa z}$ 的约定。均匀无损介质的近轴复振幅满足
$$
 i\partial_z u=-\frac{1}{2\kappa}\Delta u .
$$
令 $I=|u|^2$。对足够光滑的振幅逐点求导，得到
$$
 \partial_z I
  =-\frac1\kappa\operatorname{Im}(\bar u\,\Delta u)
  =-\frac1\kappa\nabla\cdot\operatorname{Im}(\bar u\,\nabla u).
 \tag{33.1}
$$
第二个等号用到 $\nabla\bar u\cdot\nabla u$ 是实数。若在测量平面上可写 $u=\sqrt I\,e^{i\phi}$，且选择了连续相位 $\phi$，这里的虚部就是 $I\nabla\phi$。于是
$$
 -\nabla\cdot(I\nabla\phi)=f,\qquad f=\kappa\partial_z I .
 \tag{33.2}
$$
这叫强度输运方程。它由近轴波动模型直接给出，不要求此处的 $\phi$ 很小；不过从两张相距有限的图片求 $\partial_z I$ 又引入了近似，会在下一章单独处理。推导和实际边界条件的早期处理见 [Teague 的原文](https://doi.org/10.1364/JOSA.73.001434)。

## 33.2　全亮的周期视场给出一个椭圆问题

先把视场理想化为 $\mathbb T^d=(\mathbb R/2\pi\mathbb Z)^d$，并假定相位可选成单值的实周期函数。积分 (33.2) 得 $\int f=0$，这是周期通量无净泄漏的相容条件。实际拍到图像再裁成矩形，边缘不自动满足周期条件；换成有限孔径还需要另给边界条件。

记 $H^1_\diamond=\{\psi\in H^1(\mathbb T^d):\int\psi=0\}$。在它上面以 $\|\nabla\psi\|_2$ 作范数，记对应的对偶范数为 $\|f\|_{-1,\diamond}$；常数上的 $f$ 值取零。Poincaré 不等式保证这个空间对梯度范数完备。

**定理 33.1（正强度下的相位反演）。** 若 $I\in L^\infty$ 且 $I\ge m>0$，则每个上述对偶数据 $f$ 都有唯一的零均值弱解 $\phi\in H^1_\diamond$，并满足
$$
 \|\nabla\phi\|_2\le m^{-1}\|f\|_{-1,\diamond}.
 \tag{33.3}
$$
若测得 $\widetilde I\ge m$、$\widetilde f$ 且反演得 $\widetilde\phi$，则
$$
 \|\nabla(\widetilde\phi-\phi)\|_2
 \le\frac{\|\widetilde f-f\|_{-1,\diamond}
        +\|\widetilde I-I\|_\infty\|\nabla\phi\|_2}{m}.
 \tag{33.4}
$$

**证明。** 弱式是 $a_I(\phi,\psi)=\langle f,\psi\rangle$，其中 $a_I(v,\psi)=\int I\nabla v\cdot\nabla\psi$。它被 $\|I\|_\infty$ 控制，并有 $a_I(v,v)\ge m\|\nabla v\|_2^2$，故 Lax–Milgram 给存在唯一性。取 $\psi=\phi$ 得 (33.3)。两条弱式相减并统一把左边写为 $a_{\widetilde I}$，得到
$$
 a_{\widetilde I}(\widetilde\phi-\phi,\psi)
  =\langle\widetilde f-f,\psi\rangle
       -\int(\widetilde I-I)\nabla\phi\cdot\nabla\psi .
$$
取 $\psi=\widetilde\phi-\phi$，用强制性和 Cauchy–Schwarz 即得 (33.4)。$\square$

这个方程也等价于最小化 $\tfrac12\int I|\nabla v|^2-\langle f,v\rangle$。因此幅值亮的区域与暗的区域不能一律按平均亮度加权。只有 $I=I_0$ 为常数时，才直接退成 Poisson 问题。采用横向频率 $q\in\mathbb Z^d$，
$$
 \widehat\phi(q)=\frac{\widehat f(q)}{I_0|q|^2}\ \ (q\ne0),\qquad
 \widehat\phi(0)=0 .
 \tag{33.5}
$$
常数相位从任何强度中都读不出来，零均值只是给这一自由度定一个参考。

## 33.3　相位绕转和暗区是两个不同的例外

在一维周期视场，$u(x,z)=\sqrt{I_0}\exp[i\ell x-i\ell^2z/(2\kappa)]$，$\ell\in\mathbb Z$，让每个 $z$ 的强度都等于 $I_0$。不同整数 $\ell$ 意味着相位沿一圈改变了不同的 $2\pi$ 倍数，尽管复振幅连续不为零，仍不能将 $\phi=\ell x$ 取为周期实函数。定理 33.1 假定了这个绕转成分不存在或已经另行固定；它不是只凭局部亮度判定横向匀速光流。

另一种情况是 $I$ 含有真正的暗区。若两个有光的区域被暗带分开，可以改变其中一块的常数相位而不改变该平面的 $I$ 和 $\partial_z I$，因为相位的过渡可以完全放在 $I=0$ 的地方。以后传播到两束光重新叠加的平面，强度则可能改变。这不是把定理中的常数 $m$ 选得不够巧，而是测量本来没有读到各亮区之间的相对相位。

## 习题

<div data-mb-exercise="ch33-ex01">

**33.1　一开始是等亮的，哪里会先变亮。** 在 $\mathbb T$ 上设 $u(x,0)=\sqrt{I_0}\exp[i\varepsilon\cos(\ell x)]$，$\ell\ge1$ 为整数，$I_0>0,\varepsilon>0$。求出 $\partial_z I(x,0)$，比较相位波峰和波谷处。计算是否需要把指数对 $\varepsilon$ 线性化？

</div>

<div data-mb-exercise="ch33-ex02">

**33.2　不均匀照明不是一条常数。** 在 $\mathbb T$ 上取 $I(x)=1+\delta\cos x$、$|\delta|<1$，$f(x)=\sin x+\delta\sin(2x)$。积分 (33.2) 并用周期性求 $\phi'$，再给出零均值相位。若误把照明替换为平均值 $1$，零均值的解出现了什么额外结构？

</div>

<div data-mb-exercise="ch33-ex03">

**33.3　稳定常数能不能普遍变小。** 取 $I=I_0=m$。分别从 Fourier 系数和弱式证明 (33.3) 此时是等式。若 $\widetilde I=I_0+\epsilon$ 仍为正，且 $\widetilde f=f$，直接算出相位梯度的差。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4　所有平面都等亮，是否就没有相位差。** 验证第 33.3 节的平面波是近轴方程的解，说明 $\ell=0$ 与 $\ell=1$ 不是相差一个全局常数相位。指出定理 33.1 的哪个前提排除了后者。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5　暗带能隐去什么。** 取两个非零的实非负平滑函数 $a,b$，其闭支撑位于周期视场中互不相交的开集内。令入射平面的 $u_\theta=a+e^{i\theta}b$，证明 $I,\partial_z I$ 都不依赖 $\theta$。如果传播后两部分复振幅在某一点的乘积不为零，该点的强度还独立于 $\theta$ 吗？

</div>

[查看习题解答](SOLUTIONS.md#第三十三章)
