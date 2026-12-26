# 第八十章　Hermitization：怎样用实轴上的奇异值读回平面谱

非正规矩阵的特征值生活在复平面上，不能直接使用 Hermitian 矩阵的实轴 Stieltjes 反演。但平面谱测度存在另一个确定性入口：它的对数势等于移位矩阵的对数行列式，又等于全部移位奇异值的对数均值。这样可以把一个复平面的谱统计问题分成关于 Hermitian 块矩阵的预解式和二维 Laplace 算子两个部分。我们从有限维恒等式出发，明确其中对数奇异性及正则化操作的范围。

## 80.1　平面谱的对数势

对任意 $n$ 阶复矩阵 $A$（不要求正规或谱简单），记带代数重数的特征值为 $\lambda_1,\ldots,\lambda_n$，经验测度为
$$
\nu_A=\frac1n\sum_{j=1}^n\delta_{\lambda_j}.
$$
定义对数势
$$
U_A(z)=\int\log|z-w|\,d\nu_A(w)
=\frac1n\log|\det(A-zI)|.
\tag{80.1}
$$
在有限个谱点处取值 $-\infty$，这不妨碍其作为局部可积函数使用，因为 $\int_0^\varepsilon r|\log r|\,dr<\infty$。等号来自特征多项式的因式分解，符号 $(-1)^n$ 对模无影响。

**引理 80.1（平面对数的分布 Laplace 算子）。** 对任意 $w\in\mathbb C$ 和实值 $\varphi\in C_c^2(\mathbb C)$，记 $\Delta=\partial_x^2+\partial_y^2$，则
$$
\int_{\mathbb C}\log|z-w|\,\Delta\varphi(z)\,d^2z=2\pi\varphi(w).
\tag{80.2}
$$

**证明。** 平移令 $w=0$。选大圆盘包含 $\varphi$ 的支撑于内部，挖去半径 $\varepsilon$ 的小圆盘；在剩余环域 $\log r$ 光滑调和。Green 第二恒等式将积分化为边界项 $\int(\log r\,\partial_{\boldsymbol n}\varphi-\varphi\,\partial_{\boldsymbol n}\log r)\,ds$。外边界上 $\varphi$ 与导数均为零；内圆周的外法向量指向圆心，所以 $\partial_{\boldsymbol n}\log r=-1/\varepsilon$，且 $ds=\varepsilon\,d\theta$。第一个边界项绝对值至多 $2\pi\varepsilon|\log\varepsilon|\|\nabla\varphi\|_\infty$，趋于零；第二项为 $\int_0^{2\pi}\varphi(\varepsilon e^{i\theta})d\theta\to 2\pi\varphi(0)$。挖去小圆盘的积分由局部对数可积性趋于零，因此得式。证毕。

**命题 80.2（从势读谱）。** 对上述测试函数，
$$
\int\varphi\,d\nu_A=\frac1{2\pi}\int_{\mathbb C}U_A(z)\Delta\varphi(z)\,d^2z.
\tag{80.3}
$$

**证明。** 将 (80.1) 的有限个对数项逐项应用 (80.2) 后除以 $n$。所有积分局部绝对可积，重根只会相应重复贡献相同项。证毕。

因此只要能够在平面上足够强地比较两张矩阵的对数势，就能够比较它们的平面谱测度；单在某一点获得势的值通常不足以做到这一点。

## 80.2　对数行列式变为奇异值均值

设 $C_z=A-zI$，全部奇异值为 $s_1(z),\ldots,s_n(z)\ge0$。令 $\mu_{A,z}=n^{-1}\sum_i\delta_{s_i(z)}$。

**命题 80.3（非正规谱的奇异值入口）。** 对所有 $z$ 不在谱中，
$$
U_A(z)=\int\log s\,d\mu_{A,z}(s)
=\frac1{2n}\log\det(C_z^*C_z).
\tag{80.4}
$$
若 $z$ 在谱中，两个对数表达可按 $-\infty$ 的扩展值理解。

**证明。** $C_z^*C_z$ 的特征值为 $s_i(z)^2$，且 $\det(C_z^*C_z)=|\det C_z|^2$；若非奇异则取实对数并除以 $2n$ 得 (80.4)。奇异时至少一个零奇异值，行列式为零，相应扩展值一致。证毕。

为把奇异值计算转换成 Hermitian 矩阵的谱，定义
$$
\mathcal H_A(z)=\begin{pmatrix}0&C_z\\ C_z^*&0\end{pmatrix}\in\mathbb C^{2n\times2n}.
$$
它的谱为 $\{s_i(z),-s_i(z):1\le i\le n\}$，零值按两倍零奇异值的重数计入。确切地，若 $C_z=U\Sigma V^*$ 为奇异值分解，则以 $\operatorname{diag}(U,V)$ 酉共轭后得到上右、下左都为 $\Sigma$ 的块矩阵，每对坐标上都是 $\left(\begin{smallmatrix}0&s_i\\s_i&0\end{smallmatrix}\right)$。这就是 Hermitization 的有限矩阵构造：不是把 $A$ 本身当成 Hermitian，而是将每个复移位的问题转成一张新的 Hermitian 阵。

## 80.3　预解式控制正则化势的导数

对 $\eta>0$，定义
$$
U_{A,\eta}(z)=\frac1{2n}\log\det(C_z^*C_z+\eta^2I)
=\frac1{2n}\sum_i\log(s_i(z)^2+\eta^2).
$$
又令 Hermitian 块阵的 Stieltjes 变换采用本书的 $(H-\zeta I)^{-1}$ 约定：
$$
m_{A,z}(\zeta)=\frac1{2n}\operatorname{tr}(\mathcal H_A(z)-\zeta I)^{-1},\qquad \operatorname{Im}\zeta>0.
$$

**定理 80.4（正则化势的预解式积分）。** 对任意 $A,z$ 和 $\eta>0$，
$$
m_{A,z}(i\eta)=\frac{i\eta}{n}\sum_{j=1}^n\frac1{s_j(z)^2+\eta^2},
\qquad
\frac{\partial U_{A,\eta}(z)}{\partial\eta}=\operatorname{Im}m_{A,z}(i\eta).
\tag{80.5}
$$
进一步，
$$
U_{A,\eta}(z)=\log\eta+
\int_\eta^\infty\left(\frac1t-\operatorname{Im}m_{A,z}(it)\right)dt.
\tag{80.6}
$$

**证明。** 利用块谱的 $\pm s$ 对称性，成对相加
$$
\frac1{s-i\eta}+\frac1{-s-i\eta}=\frac{2i\eta}{s^2+\eta^2},
$$
再除以 $2n$ 得第一式。逐项求正则化势关于 $\eta$ 的导数即为虚部，得第二式。又
$$
U_{A,t}(z)-\log t=\frac1{2n}\sum_j\log(1+s_j^2/t^2)\to0
\quad(t\to\infty),
$$
且 $1/t-\operatorname{Im}m(it)=n^{-1}\sum_j s_j^2/[t(s_j^2+t^2)]$ 非负，在无穷远按 $t^{-3}$ 衰减。对第二式从 $\eta$ 到无穷积分即可得到 (80.6)。证毕。

正则化势随 $\eta\downarrow0$ 单调下降到 (80.1)，在非谱点处有限收敛。对每张固定有限矩阵，它还在平面局部 $L^1$ 收敛：对 $0<\eta\le1$，有 $0\le U_{A,\eta}-U_A\le U_{A,1}-U_A$ 几乎处处；右端局部可积，因为 $U_{A,1}$ 是平面上的连续函数而 $U_A$ 局部可积。支配收敛即得。因此命题 80.2 还能通过先 $\eta\downarrow0$ 再计算积分来使用。

但是对一列不断增大的矩阵，最后这个固定维数的支配函数也随矩阵变化；要将大矩阵极限与 $\eta\downarrow0$ 互换，必须取得统一的小奇异值及大奇异值对数尾控制。第七十九章给出的高斯扰动估计正是一种这样的控制。

## 习题

[查看本章题解](SOLUTIONS.md#第八十章)

<div data-mb-exercise="ch80-ex01">

**习题 80.1。** 对 $A=\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)$，直接求对数势 $U_A(z)$，并利用 (80.3) 计算任意 $\varphi\in C_c^2$ 的谱积分，核查重根计数。

</div>

<div data-mb-exercise="ch80-ex02">

**习题 80.2。** 对任意一阶复矩阵 $A=(a)$，写出 $\mathcal H_A(z)$ 的两个特征值、正则化势及 $m_{A,z}(i\eta)$，再直接求 $\eta$ 导数核对 (80.5)。

</div>

<div data-mb-exercise="ch80-ex03">

**习题 80.3。** 对固定矩阵、固定 $z$ 与 $\eta>0$，证明 $0\le U_{A,\eta}(z)-\log\eta\le \|A-zI\|_F^2/(2n\eta^2)$，用以说明 (80.6) 的无穷远边界值。

</div>

<div data-mb-exercise="ch80-ex04">

**习题 80.4。** 若固定 $z$ 不是矩阵 $A$ 的特征值，令最小移位奇异值为 $a>0$。证明 $0\le U_{A,\eta}(z)-U_A(z)\le \eta^2/(2a^2)$，并说明为何当 $a\to0$ 时不能用该界独自控制大矩阵极限。

</div>

<div data-mb-exercise="ch80-ex05">

**习题 80.5。** 对任意 Hermitian $A$ 与 $z=x+iy$，$y\ne0$，证明其 $\mu_{A,z}$ 的全部奇异值为 $\sqrt{(\lambda_j-x)^2+y^2}$（$\lambda_j$ 实）。写出对应的对数势，说明其为何与实轴谱测度相容。

</div>
