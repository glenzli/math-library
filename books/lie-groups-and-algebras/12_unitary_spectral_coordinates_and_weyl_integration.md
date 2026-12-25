# 第十二章　酉矩阵的特征值为什么不能独立均匀取

上一章的 $\mathrm{SU}(2)$ 公式里，特征角两端的权重很小；这不是挑选角度坐标时偶然出现的修正。如果两个酉特征值渐渐靠近，原来能够改变矩阵的一种特征向量旋转就越来越不易分辨。在 $\mathrm U(n)$ 中，每对不同特征值都贡献一张这样的实二维平面。逐张平面计算面积缩放，便能从 Haar 体积直接推导特征角的联合权重。

## 12.1 特征基坐标

设 $n$ 为正整数。令 $\mathbb T=\{z\in\mathbb C:|z|=1\}$，$T\subset\mathrm U(n)$ 是对角酉矩阵组成的群。用 $D(z)=\operatorname{diag}(z_1,\ldots,z_n)$，以 $\mathrm U(n)/T$ 中的左陪集 $[Q]=QT$ 表示一组有序特征轴。这个陪集是 $Q$ 在 $T$ 的右乘作用下的轨道，因而各列向量的相位已被商去。谱定理说明
$$
\Psi([Q],z)=QD(z)Q^*
$$
取遍 $\mathrm U(n)$。对有两两不同特征值的矩阵，原像恰有 $n!$ 个：先排定全部特征值的顺序，再取对应单位特征向量，各个相位已被商去。

在 $\mathrm U(n)$ 的切空间上使用由单位元内积 $\langle X,Y\rangle=\operatorname{Re}\operatorname{tr}(X^*Y)$ 平移得到的度量。内积在酉共轭下不变，因此度量同时左、右不变；其归一化体积就是 Haar 概率测度。在商上用斜 Hermitian 矩阵的非对角部分给单位陪集的度量，再左平移。这个定义不依赖代表元，因为对角酉共轭保持这些非对角方向及其内积。在单位陪集附近，可以先把 $\exp X$ 的陪集作为坐标，其中 $X$ 斜 Hermitian 且对角为零：映射 $(X,Y)\mapsto\exp X\exp Y$ 在零点的导数是 $(X,Y)\mapsto X+Y$，当 $Y$ 是对角斜 Hermitian 矩阵时是同构，逆函数定理给出所需局部坐标。左平移给全商中的坐标。在 $T$ 上的乘积角度度量为 $\sum_j\mathrm d\theta_j^2$，其中 $z_j=e^{i\theta_j}$。

## 12.2 每一对轴贡献一个面积因子

计算 $([I],z)$ 处的微分，并将输出左乘 $D(z)^*$ 搬回单位元。角度方向给出对角分量 $i\operatorname{diag}(\dot\theta_1,\ldots,\dot\theta_n)$，大小保持。固定角度而改变特征基 $Q=\exp(tX)$ 时，导数在原处为 $XD-DX$。搬回以后，非对角位置 $(a,b)$ 的分量是 $(z_b/z_a-1)X_{ab}$。对 $a<b$，$X_{ab}$ 是自由复数，而 $X_{ba}=-\overline{X_{ab}}$，故这一对坐标是一张实二维平面；输入与输出的范数都用 $\sqrt2$ 乘该复数的模。复乘一个数会把实面积乘以该数模长的平方。因此完整的绝对 Jacobian 为
$$
J(z)=\prod_{1\le a<b\le n}|z_b-z_a|^2 .
\tag{12.1}
$$
在任意 $[Q]$ 处，左平移商坐标并共轭输出，都是等距，故仍得同一因子。

当有重特征值时，$z$ 落在 $\{z_a=z_b\}$ 的有限并里。每张这样的子环面维数比 $T$ 少一，乘上 $\mathrm U(n)/T$ 仍比 $\mathrm U(n)$ 低一维。其光滑像为零体积：在坐标中，对有界小块使用有界导数的 Lipschitz 估计，以边长 $h$ 的小立方覆盖定义域，像的高一维体积上界为 $O(h)$；可数地覆盖各坐标小块即得。因而换元只需在特征值两两不同处做，那里 Jacobian 非零，每点恰被数 $n!$ 次。

## 12.3 Haar 类积分的准确归一化

**定理 12.1（酉群的 Weyl 积分公式）。** 设 $F$ 是 $\mathrm U(n)$ 上的可积类函数，即在共轭下不变。以 $\nu$ 记 $\mathbb T$ 上的均匀概率测度，有
$$
\int_{\mathrm U(n)}F(U)\,\mathrm dU
 =\frac1{n!}\int_{\mathbb T^n} F(D(z))
  \left|\det\bigl(z_j^{n-i}\bigr)_{i,j=1}^n\right|^2\,\mathrm d\nu^{\otimes n}(z).
\tag{12.2}
$$

**证明。** 按谱坐标换元，$F\circ\Psi$ 与 $[Q]$ 无关，积掉商坐标后得到一个常数乘 $\int F(D(z))J(z)\,\mathrm d\nu^{\otimes n}(z)$。这里可先对非负函数换元，再用可积性处理复值函数。行列式 $V(z)=\det(z_j^{n-i})$ 对换任意两变量会变号，所以可被所有 $z_i-z_j$ 整除；总次数恰等于这些互不相伴的因子次数之和，任一阶梯单项式的系数又为 $\pm1$。于是 $J=|V|^2$。行列式展开后有 $n!$ 个不同的整数幂单项式，每个系数绝对值为一；各坐标的整数幂在均匀测度下彼此正交。故 $\int_{\mathbb T^n}|V|^2\,\mathrm d\nu^{\otimes n}=n!$。代入 $F=1$ 得换元常数为 $1/n!$。$\square$

**例 12.2。** 当 $n=2$，把两个特征值等概率地随机标为 $1,2$。其角度差 $\theta_1-\theta_2$（模 $2\pi$）相对均匀测度的密度是 $1-\cos(\theta_1-\theta_2)$。因为 $|z_1-z_2|^2=2-2\cos(\theta_1-\theta_2)$，除以 $2!$ 后只依赖角差，共同角度可直接积分掉。在每个特征角都没有偏好方向的同时，两个角度并不彼此独立。

## 习题

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 在 $\mathrm U(2)$ 中取 $D=\operatorname{diag}(1,-1)$、$X=\begin{pmatrix}0&w\\-\bar w&0\end{pmatrix}$，直接算 $D^*[X,D]$。对应的实面积放大多少？如果把 $-1$ 改成 $e^{i\theta}$ 又如何？

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 证明 $\mathrm U(3)$ 中有重特征值的矩阵都可写成 $zI+(w-z)vv^*$，其中 $z,w\in\mathbb T$、$v\in\mathbb C^3$ 的范数为一。利用这个表示单独证明这些矩阵为 Haar 零测集。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 在例 12.2 中，两个特征角的较短弧长不超过 $a$ 的概率是多少？取 $0\le a\le\pi$。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 不用 (12.2) 而只用 Haar 左不变性，证明 $\det U$ 在 $\mathbb T$ 上均匀，进而算出 $\mathbb E(\det U)^k$ 对每个整数 $k$ 的值。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 不借用下一章的迹公式，直接用矩阵元的对角相位不变性和酉条件算出 $\mathbb E|\operatorname{tr} U|^2$，并求 $\mathbb E\sum_{a<b}|z_a-z_b|^2$。

</div>

[查看本章题解](SOLUTIONS.md#第十二章)
