# 第三十一章　特征值之间还有什么：从二阶椭圆到数值域

矩阵的特征值不能完全确定其在各单位向量上的二次型取值。将所有 $x^*Ax$ 的取值组成复平面中的集合，即矩阵的数值域。本章求出二阶矩阵的数值域及椭圆参数，证明一般矩阵数值域的凸性，并通过支持函数刻画其边界和扰动稳定性。

## 31.1 二阶矩阵把球面压成一块椭圆

对 $A\in M_n(\mathbb C)$，定义数值域为
$$
 W(A)=\{x^*Ax:x\in\mathbb C^n,\ \|x\|_2=1\}.
 \tag{31.1}
$$
单位球面为紧集，且二次型连续，故 $W(A)$ 紧。数值域在酉相似变换下不变；矩阵加标量单位阵或乘标量，分别对应数值域的平移或复数倍缩放。每一个特征值都属于 $W(A)$，这可由相应单位特征向量代入定义得到。

**定理 31.1（二阶椭圆）。** 设 $A$ 的二阶 Schur 形为
$$
 \begin{pmatrix}\lambda_1&b\\0&\lambda_2\end{pmatrix}.
$$
则 $W(A)$ 是以 $(\lambda_1+\lambda_2)/2$ 为中心、以 $\lambda_1,\lambda_2$ 为焦点的闭椭圆盘；它的长、短半轴分别为
$$
 \frac12\sqrt{|\lambda_1-\lambda_2|^2+|b|^2},\qquad \frac{|b|}{2}.
 \tag{31.2}
$$
短轴为零时，椭圆盘退化为连接两个特征值的线段；两焦点重合时为圆盘，其半径为零时退化为一点。

**证明。** 对 $A$ 作相应标量平移与复旋转，可令两个对角元为 $a,-a$，其中 $a=|\lambda_1-\lambda_2|/2$ 非负；再作对角酉相似变换调整非对角元的相位，令它等于 $\beta=|b|$。对单位向量 $(u,w)$，置
$$
 X=2\operatorname{Re}(\overline u w),\qquad
 Y=2\operatorname{Im}(\overline u w),\qquad
 Z=|u|^2-|w|^2 .
$$
这些三元组恰遍历 $X^2+Y^2+Z^2=1$ 所定义的单位球面，等式可由 $|u|^2+|w|^2=1$ 直接展开验证；反之，若 $Z>-1$，可取 $u=\sqrt{(1+Z)/2}$、$w=(X+iY)/(2u)$，而 $Z=-1$ 时取 $(0,1)$。对应的二次型值为
$$
 \left(aZ+\frac{\beta}{2}X\right)+i\frac{\beta}{2}Y .
 \tag{31.3}
$$
这是从三维实空间到二维平面的线性映射。其核非零，所以单位球内的任一点都可以沿核中的方向延伸至单位球面，而像保持不变；球面与整个闭球的像相同。故非退化椭圆的内部也属于该线性映射的像。两个坐标行向量 $(\beta/2,0,a)$、$(0,\beta/2,0)$ 正交，相应的两个奇异值为 $\sqrt{a^2+\beta^2/4}$ 和 $\beta/2$。椭圆中心至焦点的距离为两个半轴平方差的平方根，等于 $a$；作逆向旋转和平移即得结论。

## 31.2 任意两点只需要压缩到二维

**定理 31.2（Toeplitz–Hausdorff 凸性）。** 任意复方阵的数值域 $W(A)$ 都是凸集。经典来源之一是 Hausdorff 的 [Der Wertvorrat einer Bilinearform](https://link.springer.com/article/10.1007/BF01292610)。

**证明。** 取数值域中的两个值 $x^*Ax$、$y^*Ay$。若 $x,y$ 共线，则两个值相同；否则令 $Q$ 的两列为 $\operatorname{span}\{x,y\}$ 的一组标准正交基。矩阵 $Q^*AQ$ 的数值域包含这两个值，且包含于 $W(A)$，因为 $(Qz)^*A(Qz)=z^*(Q^*AQ)z$ 且 $\|Qz\|=\|z\|$。由二阶椭圆定理，连接二者的整条线段也属于这个压缩数值域。因此任意两点之间的线段均包含于 $W(A)$。

正规矩阵可酉对角化，它的数值域恰为各特征值的凸包，因为 $x^*Ax=\sum_j|x_j|^2\lambda_j$，任意非负且和为一的权重均可由某单位向量的坐标绝对值平方实现。非正规时凸包仍在 $W(A)$ 内，但一般不等于整个 $W(A)$。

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

**证明。** 对每个单位向量，$\operatorname{Re}(e^{-i\theta}x^*Ax)=x^*H_\theta x$。Hermitian 谱分解表明后者为各实特征值的加权平均，故最大值和等号条件均如命题所述。再固定同一 $x$ 得 $|x^*(A-B)x|\le\|A-B\|_2$：每个 $W(A)$ 的点均存在一个相应的 $W(B)$ 的点，其距离不超过该范数，反向比较同理，故得 Hausdorff 距离界。

最大特征值简单时，单位特征向量之间只相差一个模为一的标量，故支持线与数值域仅交于一点 $z_\theta$。这时还可将其写为 $z_\theta=e^{i\theta}(h_A(\theta)+i h_A'(\theta))$：设 $g(t,z)=\operatorname{Re}(e^{-it}z)$，取 $z_{\theta+s}$ 为邻近方向的任一最大点。由 $W(A)$ 紧，任一 $s\to0$ 的最大点序列的收敛子列之极限仍最大化 $g(\theta,\cdot)$：对任意 $z\in W(A)$，由 $g(\theta+s,z_{\theta+s})\ge g(\theta+s,z)$ 取极限即得。最大点唯一，故 $z_{\theta+s}\to z_\theta$。由两方向的最大化性质，$g(\theta+s,z_\theta)-g(\theta,z_\theta)\le h_A(\theta+s)-h_A(\theta)\le g(\theta+s,z_{\theta+s})-g(\theta,z_{\theta+s})$。两边除以 $s$（当 $s<0$ 时不等号反向），由 $\partial_tg(t,z)=\operatorname{Im}(e^{-it}z)$ 的连续性及上述收敛，两端差商均趋于 $\operatorname{Im}(e^{-i\theta}z_\theta)$。因此 $h_A'(\theta)=\operatorname{Im}(e^{-i\theta}z_\theta)$。若最大特征值有重数，则须考察最大特征子空间上的二次型取值集合，不能仅由一个任意特征向量确定整个支持面。

## 31.4 习题

<div data-mb-exercise="ch31-ex01">

**31.1** 求 $\operatorname{diag}(1,4)$ 的数值域，并说明特征值集合与数值域为何不同。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2** 对 $A=\left(\begin{smallmatrix}1&2\\0&-1\end{smallmatrix}\right)$，求数值域的半轴与焦点，并从 $H_\theta$ 独立求支持函数核对椭圆。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3** 设 $A=\left(\begin{smallmatrix}0&2\\0&0\end{smallmatrix}\right)$。不借助 (31.2)，直接写单位向量参数，证明每一个模不超过一的复数都能取到，即所得数值域为闭单位圆盘。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4** 证明 $W(A^*)$ 是 $W(A)$ 的逐点复共轭，再证明 $W(A\oplus B)=\operatorname{conv}(W(A)\cup W(B))$，并处理分块向量为零的情形。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5** 取 $A=\operatorname{diag}(-1,1,i)$。分别求支持方向 $\theta=\pi/2$ 和 $\theta=-\pi/2$ 上的全部最大点，并解释最大特征值重数与取等集合的关系。

</div>

[查看习题解答](SOLUTIONS.md#第三十一章)
