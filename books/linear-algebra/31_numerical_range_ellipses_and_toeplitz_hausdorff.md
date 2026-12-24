# 第三十一章　特征值之间还有什么：从二阶椭圆到数值域

两个矩阵可以有完全相同的特征值，其中一个却在某些单位方向上放大内积，另一个没有。把所有 $x^*Ax$ 画在复平面上，就能看见沿各方向的作用，而不用先找一组特征向量。最小的非平凡情况已经不是几颗点，而是一块填满的椭圆；这里先算清它的轴和焦点，再说明任意维数为何仍然留下一个凸区域。

## 31.1 二阶矩阵把球面压成一块椭圆

对 $A\in M_n(\mathbb C)$，定义数值域为
$$
 W(A)=\{x^*Ax:x\in\mathbb C^n,\ \|x\|_2=1\}.
 \tag{31.1}
$$
单位球面紧，故 $W(A)$ 紧。酉换基不改变它；矩阵加标量单位阵或乘标量，对数值域分别相当于平移或复数倍缩放。每一个特征值都属于 $W(A)$，取对应的单位特征向量即可。

**定理 31.1（二阶椭圆）。** 设 $A$ 的二阶 Schur 形为
$$
 \begin{pmatrix}\lambda_1&b\\0&\lambda_2\end{pmatrix}.
$$
则 $W(A)$ 是以 $(\lambda_1+\lambda_2)/2$ 为中心、以 $\lambda_1,\lambda_2$ 为焦点的闭椭圆盘；它的长、短半轴分别为
$$
 \frac12\sqrt{|\lambda_1-\lambda_2|^2+|b|^2},\qquad \frac{|b|}{2}.
 \tag{31.2}
$$
短轴为零时解读为连接两个特征值的线段；两个焦点重合时是圆盘，也允许退化为一点。

**证明。** 从 $A$ 减去中心并整体旋转，可令两个对角值为 $a,-a$，其中 $a=|\lambda_1-\lambda_2|/2$ 非负；随后用对角酉矩阵改变非对角项的相位，令它等于 $\beta=|b|$。对单位向量 $(u,w)$，置
$$
 X=2\operatorname{Re}(\overline u w),\qquad
 Y=2\operatorname{Im}(\overline u w),\qquad
 Z=|u|^2-|w|^2 .
$$
这些三元组恰好运行在 $X^2+Y^2+Z^2=1$ 的单位球面，因为等式由 $|u|^2+|w|^2=1$ 展开即得；反过来若 $Z>-1$，可取 $u=\sqrt{(1+Z)/2}$、$w=(X+iY)/(2u)$，而 $Z=-1$ 时取 $(0,1)$。对应的二次型值为
$$
 \left(aZ+\frac{\beta}{2}X\right)+i\frac{\beta}{2}Y .
 \tag{31.3}
$$
这是从三维实空间到二维平面的线性映射。其核非零，所以单位球内的任一点都可以沿核方向补到球面而不改映像；球面与整个闭球的像相同。这一步说明椭圆内部也会出现。两个坐标行向量 $(\beta/2,0,a)$、$(0,\beta/2,0)$ 正交，伸缩系数分别是 $\sqrt{a^2+\beta^2/4}$ 和 $\beta/2$。焦距由二者平方差的平方根得到，等于 $a$；旋转平移回原处即得结论。

## 31.2 任意两点只需要压缩到二维

**定理 31.2（Toeplitz–Hausdorff 凸性）。** 任意复方阵的数值域 $W(A)$ 都是凸集。经典来源之一是 Hausdorff 的 [Der Wertvorrat einer Bilinearform](https://link.springer.com/article/10.1007/BF01292610)。

**证明。** 取两个值 $x^*Ax$、$y^*Ay$。若 $x,y$ 共线则两个值相同；否则令 $Q$ 的两列为 $\operatorname{span}\{x,y\}$ 的一组正交单位基。矩阵 $Q^*AQ$ 的数值域包含这两个值，且包含于 $W(A)$，因为 $(Qz)^*A(Qz)=z^*(Q^*AQ)z$ 且 $\|Qz\|=\|z\|$。由二阶椭圆定理，二者的整条连线也属于这个压缩数值域。因此任意两点之间的线段留在 $W(A)$ 内。

正规矩阵可在单位正交基下对角化，它的数值域恰为各特征值的凸包，因为 $x^*Ax=\sum_j|x_j|^2\lambda_j$，任意非负且和为一的权都能这样得到。非正规时凸包仍在 $W(A)$ 内，但一般不等于整个 $W(A)$。

## 31.3 沿一个方向看，只需解 Hermitian 特征值问题

定义方向角 $\theta$ 的支持函数
$$
 h_A(\theta)=\max_{z\in W(A)}\operatorname{Re}(e^{-i\theta}z),\qquad
 H_\theta=\frac{e^{-i\theta}A+e^{i\theta}A^*}{2}.
$$

**命题 31.3（支持线与扰动）。** 有
$$
 h_A(\theta)=\lambda_{\max}(H_\theta),\qquad
 d_H(W(A),W(B))\le\|A-B\|_2
 \tag{31.4}
$$
（$A,B$ 同阶）。对任意 $\theta$，支持线上的点恰为来自 $H_\theta$ 最大特征子空间内的单位向量的二次型值。

**证明。** 对每个单位向量，$\operatorname{Re}(e^{-i\theta}x^*Ax)=x^*H_\theta x$。Hermitian 谱分解使后者成为实特征值的加权平均，故最大值以及何时取等都如所述。再比较同一个 $x$ 得 $|x^*(A-B)x|\le\|A-B\|_2$：每个 $W(A)$ 的点都有这样一个 $W(B)$ 的点与它相距至多该范数，反过来亦然，故得 Hausdorff 距离界。

最大特征值简单时，特征向量只相差相位，故支持线只碰到一点 $z_\theta$。这时还可将其写为 $z_\theta=e^{i\theta}(h_A(\theta)+i h_A'(\theta))$：相邻方向的任何最大点在角度趋回 $\theta$ 时都趋于唯一的 $z_\theta$，以这个点和相邻方向的最大点分别估计支持函数的差商，夹出 $h_A'(\theta)=\operatorname{Im}(e^{-i\theta}z_\theta)$。若最大特征值有重数，则需检查其子空间里能否得到整段支持面，不能总用一个特征向量代表它。

## 31.4 习题

<div data-mb-exercise="ch31-ex01">

**31.1** 求 $\operatorname{diag}(1,4)$ 的数值域，并说明哪一组计算只保留特征值、哪一组允许中间的所有实数。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2** 对 $A=\left(\begin{smallmatrix}1&2\\0&-1\end{smallmatrix}\right)$，求数值域的半轴与焦点，并从 $H_\theta$ 独立求支持函数核对椭圆。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3** 设 $A=\left(\begin{smallmatrix}0&2\\0&0\end{smallmatrix}\right)$。不借助 (31.2)，直接写单位向量参数，证明每一个模不超过一的复数都能取到，而不是只有单位圆周。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4** 证明 $W(A^*)$ 是 $W(A)$ 的逐点复共轭，并证明 $W(A\oplus B)=\operatorname{conv}(W(A)\cup W(B))$，包括某个分块上的向量恰好为零的情况。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5** 取 $A=\operatorname{diag}(-1,1,i)$。分别求支持方向 $\theta=\pi/2$ 和 $\theta=-\pi/2$ 上的全部最大点，并解释最大特征值重数与取等集合的关系。

</div>

[查看习题解答](SOLUTIONS.md#第三十一章)
