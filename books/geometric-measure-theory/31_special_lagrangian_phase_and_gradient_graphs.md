# 第三十一章　同是拉格朗日图，为什么还要检查一个相位

上一章的校准挑出的是复切平面：$J$ 把切平面送回自己。本章要看另一种正好相反的平面：$J$ 把切方向送到法向，这就是拉格朗日条件。它只说明辛形式在切平面上消失，尚不能给面积最小。要获得校准，还要让复体积在整张面上朝同一个相位。对梯度图，这个相位能从一个平常就会计算的 Hessian 读出，进而得到一个椭圆偏微分方程，以及可以用来检验算法或直觉的非平面例子。

## 31.1　复行列式何时恰好等于真实体积

在 $\mathbb C^n$ 取全纯体积形式 $\Omega=dz_1\wedge\cdots\wedge dz_n$，用固定实数 $\theta$ 定义 $\phi_\theta=\operatorname{Re}(e^{-\mathrm i\theta}\Omega)$。它是常系数实 $n$-形式，故闭。若 $\mathcal R$ 为欧氏径向向量场，$d(\iota_{\mathcal R}\phi_\theta)/n=\phi_\theta$（按伸缩次数 $n$，或直接逐坐标计算），故在整个欧氏空间上也恰当。

**定理 31.1（固定相位的拉格朗日校准）。** $\|\phi_\theta\|_*\le1$。一个定向单位实 $n$-平面正取等，当且仅当它是拉格朗日平面，且 $\Omega$ 在它的正定向单位标架上读为 $e^{\mathrm i\theta}$。

**证明。** 将正定向实正交单位基 $v_1,\ldots,v_n$ 当作复列向量排成矩阵 $Z$，则 $\Omega(v_1,\ldots,v_n)=\det_{\mathbb C}Z$。复列每列范数都是一；由复 Hadamard 不等式，$|\det Z|\le1$，等号当且仅当它们复正交。实内积已经正交，所以复正交当且仅当 $\omega(v_i,v_j)=0$ 对任意 $i,j$ 成立；在实维数为 $n$ 的情形就是拉格朗日。最后，若 $|\det Z|\le1$，其旋转后的实部为一恰要求原来的 $\det Z=e^{\mathrm i\theta}$。证毕。

因此满足等号条件的定向 $n$-维子流形称为**相位为 $\theta$ 的特殊拉格朗日子流形**。它的每个紧填充片都能用第三十章的 (30.1) 和 $\phi_\theta$ 得到质量最小结论；其中相位在整个比较区域必须是同一个常数。任意拉格朗日面虽然有模为一的复体积，却可能随位置变相位，不能就此选择同一份常系数形式校准。

## 31.2　梯度图把相位变成 Hessian 的方程

在 $\mathbb R^n$ 上取实函数 $u$，图的参数为 $F(x)=x+\mathrm i\nabla u(x)$，定向沿 $x$ 坐标。设 $A=D^2u$。用 $dy_j=\sum_\ell u_{j\ell}\,dx_\ell$，Hessian 对称性给出 $F^\ast\omega=0$，图确为拉格朗日。其实面积密度和复体积读数分别为
$$
\sqrt{\det(I+A^2)},\qquad
\det(I+\mathrm iA)\,dx_1\wedge\cdots\wedge dx_n .
$$
若 $\lambda_j(A)$ 为实特征值，定义连续的实角和
$$
\Theta(A)=\sum_{j=1}^n\arctan\lambda_j(A),\qquad
\frac{\det(I+\mathrm iA)}{|\det(I+\mathrm iA)|}=e^{\mathrm i\Theta(A)}.
\tag{31.1}
$$
这里每个 $\arctan$ 取 $(-\pi/2,\pi/2)$ 的主支，但角和可以越过单个主辐角的范围。在连通参数域上，指定 $\theta$ 后的校准要求 $\Theta(D^2u)\equiv\theta$ 模 $2\pi$，也就是在一个连续实分支上保持常数。只检验旋转后虚部为零，会把反定向的分支也混进来，还必须检验实部为正。

**命题 31.2（相位方程的椭圆性）。** 对实对称矩阵 $A,H$，$\Theta$ 的方向导数是
$$
D\Theta(A)[H]=\operatorname{tr}\big((I+A^2)^{-1}H\big).
\tag{31.2}
$$
因此当 $H$ 半正定且非零，导数严格正。若 $\|A\|\le L$，线性化的系数矩阵夹在 $(1+L^2)^{-1}I$ 与 $I$ 之间。

**证明。** 用局部连续的对数读取 $\arg\det(I+\mathrm i(A+tH))$。对数行列式求导给 $\operatorname{tr}((I+\mathrm iA)^{-1}\mathrm i H)$，取虚部；又 $(I+\mathrm iA)^{-1}\mathrm i=(A+\mathrm iI)(I+A^2)^{-1}$，故得到 (31.2)，不需要 $A,H$ 可交换。对称矩阵的特征值给系数界，迹与非零半正定 $H$ 的配对为正。证毕。

这给的是二阶方程的局部线性化控制，在 Hessian 无界时下界可能退化，不可据此宣称任意边值问题都有全局解。

## 31.3　二维正相位为零时，调和函数就给非平面例子

当 $n=2$，$\Theta(A)=0$ 当且仅当 $\lambda_1=-\lambda_2$，等价于 $\Delta u=0$。在二维圆盘上取
$$
u(x_1,x_2)=\frac{x_1^3-3x_1x_2^2}{3}.
$$
其 Hessian 为 $\begin{pmatrix}2x_1&-2x_2\\-2x_2&-2x_1\end{pmatrix}$，特征值是 $\pm2\sqrt{x_1^2+x_2^2}$，所以图的相位恒为零，面积密度为 $1+4(x_1^2+x_2^2)$。半径 $R$ 的图面积是 $\pi R^2+2\pi R^4$，通过 $\operatorname{Re}(dz_1\wedge dz_2)$ 认证为同边界最小。这里图是 $u$ 的**梯度图**，不是把标量 $u$ 当作高度画出的通常图。它也不可能是上一章的正向复线：拉格朗日在它的二维切面上使 $\omega$ 的值为零。

更一般的校准几何与特殊拉格朗日方程，可对照 [Harvey–Lawson《Calibrated geometries》原文](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6313-11511_2006_Article_BF02392726.pdf)，其中把余质量界与全局质量最小联系起来。

## 习题

<div data-mb-exercise="ch31-ex01" data-mb-answer="ch31-ex01-answer">

**练习 31.1。** 令 $n=2$，比较 Hessian 分别为 $\operatorname{diag}(1,-1)$ 和 $\operatorname{diag}(1,1)$ 的两个梯度图。求它们的相位、面积密度、各自的校准形式。

</div>

<div data-mb-exercise="ch31-ex02" data-mb-answer="ch31-ex02-answer">

**练习 31.2。** 在 $n=3$ 取 $A=\operatorname{diag}(2,2,4/3)$。验证 $\operatorname{Im}\det(I+\mathrm i A)=0$ 但并非正相位为零；写出正确的相位及正向读数所需的形式。

</div>

<div data-mb-exercise="ch31-ex03" data-mb-answer="ch31-ex03-answer">

**练习 31.3。** 将二维调和例子换成 $u=\operatorname{Re}(z^m)/m$，$m\ge2$，其中 $z=x_1+\mathrm i x_2$。求它的梯度图在圆盘 $|z|\le R$ 上的面积并说明最小性，不直接借用复图的面积公式。

</div>

<div data-mb-exercise="ch31-ex04" data-mb-answer="ch31-ex04-answer">

**练习 31.4。** 在 $A=\operatorname{diag}(1,2)$，沿 $H=\begin{pmatrix}1&3\\3&-2\end{pmatrix}$ 求 $\Theta$ 的一阶变化；并给任意半正定 $B$ 的一阶导数上下界。

</div>

<div data-mb-exercise="ch31-ex05" data-mb-answer="ch31-ex05-answer">

**练习 31.5。** 对标准实平面 $\mathbb R^n$ 同时把每条实轴乘上同一复相位 $e^{\mathrm i\theta/n}$，证明新平面由 $\phi_\theta$ 校准，而只给第一条轴乘 $e^{\mathrm i\theta}$、其余不转，也会得到同一相位的校准平面。说明两个不同的平面能由一份形式校准并不证明同边界填充不唯一。

</div>
