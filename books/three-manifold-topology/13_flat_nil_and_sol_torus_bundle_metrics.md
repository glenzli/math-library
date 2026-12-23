# 第十三章　底圆转完一周，哪一种三维度量会完整返回

环面纤维沿底圆绕回时，有的矩阵只旋转，有的把两方向相互剪切，有的让一个方向伸长而另一个缩短。即使普通平直度量在粘合处不能返回，也可以让度量本身沿实轴连续变化。度量的变化若正好抵消单值变换，最后就能下降到紧的环面丛。本章将这些补偿写成具体公式，而不是仅凭矩阵的名称判几何。

## 13.1 下降的检验只需看覆盖生成元

仍用第五章的约定，将 $\mathbb R^2\times\mathbb R$ 按纤维整数平移及
$$
d_A(v,t)=(A^{-1}v,t+1)
\tag{13.1}
$$
取商。这里纤维坐标可以作实线性换基，整数格相应变成另一满秩格。只须度量在所有这些平移及 $d_A$ 下不变，它便通过覆盖的局部坐标下降。

**命题 13.1（有限阶情形的平直度量）。** 当 $|\operatorname{tr}A|<2$ 或 $A=\pm I$ 时，$A$ 有限阶，且 $T_A$ 有平直度量。

**证明。** 由 Cayley–Hamilton，$A^2-(\operatorname{tr}A)A+I=0$。三个整数迹 $-1,0,1$ 分别给 $A^3=I$、$A^2=-I$、$A^3=-I$，故都有限阶；$A=\pm I$ 也有限阶。设 $A^m=I$，取正定矩阵 $H=\sum_{j=0}^{m-1}(A^j)^{\mathsf T}A^j$。将求和指标循环平移一步，得 $A^{\mathsf T}HA=H$。于是具有常系数的度量 $\mathrm dv^{\mathsf T}H\,\mathrm dv+\mathrm dt^2$ 在 (13.1) 和任意纤维平移下不变，下降为平直度量。第五章的 $m$ 层底圆覆盖对应恒等矩阵，因而是三维环面。$\square$

## 13.2 剪切由一个随高度偏转的共标架吸收

**命题 13.2（迹为 $\pm2$ 的非有限阶情形）。** 若 $\operatorname{tr}A=\pm2$ 且 $A\ne\pm I$，则在合适的整数纤维基下 $A=\sigma U_k$（$\sigma=\pm1,\ k\ne0$），下式给出下降的 Nil 型度量：
$$
\mathrm ds^2=(\mathrm dx+kt\,\mathrm dy)^2+\mathrm dy^2+\mathrm dt^2 .
\tag{13.2}
$$

**证明。** 将 $A$ 乘 $\sigma$ 令其迹变为二，再用上一章的剪切标准形，得所述坐标。此时 (13.1) 为
$$
(x,y,t)\longmapsto(\sigma(x-ky),\sigma y,t+1).
$$
它把 $\eta=\mathrm dx+kt\,\mathrm dy$ 拉回为 $\sigma\eta$，把 $\mathrm dy$ 拉回为 $\sigma\mathrm dy$，$\mathrm dt$ 不变，所以 (13.2) 不变。纤维整数平移也不变。该度量在 $\mathbb R^3$ 上齐性：除任意 $x,y$ 平移外，变换 $(x,y,t)\mapsto(x-ks y,y,t+s)$ 对任意实 $s$ 保度量，且这些变换联合作用可以将原点送到任一点。其对偶正交标架为
$$
E_x=\partial_x,\qquad E_y=\partial_y-kt\partial_x,\qquad E_t=\partial_t.
$$
唯一非零的基本对易括号是 $[E_t,E_y]=-kE_x$（以及交换顺序所得负号），这是三维 Heisenberg 型李代数；上述连续平移给出该 Nil 模型的齐性坐标。$\square$

## 13.3 拉伸与缩短用相反的指数组合

**命题 13.3（双曲单值变换的 Sol 度量）。** 若 $|\operatorname{tr}A|>2$，设 $\lambda>1$ 是较大特征值的绝对值，$a=\log\lambda$。在两条实特征方向的坐标中，
$$
\mathrm ds^2=e^{2at}\,\mathrm dx^2+e^{-2at}\,\mathrm dy^2+\mathrm dt^2
\tag{13.3}
$$
下降到 $T_A$，其通用覆盖是 Sol 模型（至整体常数缩放）。

**证明。** 两个不同的实特征值是 $\sigma\lambda,\sigma\lambda^{-1}$，其中 $\sigma=\pm1$；这是因为行列式为一且特征多项式判别式为正。覆盖生成元 (13.1) 在特征坐标中为 $(x,y,t)\mapsto(\sigma e^{-a}x,\sigma e^a y,t+1)$。第一项的两个因子相乘给 $e^{2a(t+1)}e^{-2a}=e^{2at}$，第二项同理，符号 $\sigma$ 也不改变平方。纤维格平移不影响系数。故度量下降。对任一实数 $s$，$(x,y,t)\mapsto(e^{-as}x,e^{as}y,t+s)$ 仍保度量，连同 $x,y$ 的平移使覆盖齐性。缩放坐标为 $(ax,ay,at)$ 将 (13.3) 写成 $a^{-2}$ 倍的同型 $a=1$ 度量，这正是 Sol 模型。空间 $\mathbb R^2\times\mathbb R$ 单连通，所以它是该商的通用覆盖。$\square$

因此第五章的同一类整数单值变换，不必借助抽象几何存在定理，就能分别看见平直、Nil、Sol 三种覆盖度量。重复绕底圆将 $A$ 换成 $A^m$；在双曲情形这使拉伸率的对数从 $a$ 变成 $ma$（若把新底圆的参数周期归一到一）。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 对 $\operatorname{tr}A=-1,0,1$，证明 $A$ 的阶恰为 $3,4,6$，不仅是这些数的因子。各取多少层底圆覆盖会使单值变换成为恒等？

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 对 $A=\begin{pmatrix}0&-1\\1&1\end{pmatrix}$，实际计算命题 13.1 的 $H$，验证 $A^{\mathsf T}HA=H$，并说明此度量与标准坐标的 $I$ 有何差别。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 对 $A=-U_3$ 写出覆盖生成元对三个共标架的拉回。再计算二层底圆覆盖的单值变换，并说明覆盖上如何恢复正号剪切公式。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 在 (13.3) 上用 $e^{-at}\partial_x,e^{at}\partial_y,\partial_t$ 为正交标架，由 Koszul 公式求三个坐标正交平面的截面曲率。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 对 $|\operatorname{tr}A|>2$，写出 $\operatorname{Tor}H_1(T_{A^m})$ 的阶，并证明其对数除以 $m$ 趋于 $\log\lambda$。

</div>
