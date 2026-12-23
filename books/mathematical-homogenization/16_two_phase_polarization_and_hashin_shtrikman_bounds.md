# 第十六章　只知道两种材料各占多少，还能把导热率夹得多紧

若把两种材料层层叠放，热量沿层走与穿层走会读出不同数值；只用各相的用量，最粗的界正是算术平均与调和平均。但若最后读的是各方向导热率的平均，而不是只挑有利方向，就还能利用一点信息：同一份材料图样在各方向上投影后的能量总和，是由相比例确定的。本章用这个等式得到更紧的双侧界。

## 16.1　把试探分量投到真正能当作梯度的方向上

在体积归一为一的周期胞 $Y=(0,1)^d$ 上，令
$$
a=a_1\chi_1+a_2\chi_2,\qquad 0<a_1<a_2,\quad
\chi_1+\chi_2=1,\quad \theta_i=\int_Y\chi_i,
\quad \Delta=a_2-a_1 ,
$$
其中 $\chi_i$ 是两相的指示函数，$\theta_1,\theta_2>0$。按[第四章](04_continuous_periodic_cell_and_dual_energy.md)，$A_*$ 由胞能量
$$
E\cdot A_*E=\inf_{u\in H^1_{\mathrm{per}}(Y)}\int_Y a(y)|E+\nabla u|^2\,dy
\tag{16.1}
$$
定义。给一个常数参考值 $c>0$、试探场 $p\in L^2(Y;\mathbb R^d)$，令 $\Gamma$ 为 $L^2$ 到周期梯度场的正交投影；梯度场均值为零。Poincaré 不等式保证这个梯度子空间闭，或可直接由傅里叶系数识别它：零频为零，每个非零频率 $k$ 上的向量与 $k$ 平行。反向用除以 $|k|$ 恢复零均值 $H^1$ 势函数，就得到对应的梯度场。由平方配方，
$$
\inf_u\int_Y\bigl(c|E+\nabla u|^2+2p\cdot(E+\nabla u)\bigr)
=c|E|^2+2\langle p\rangle\cdot E-\frac1c\|\Gamma p\|_2^2,
\tag{16.2}
$$
其中 $\langle p\rangle=\int_Y p$。余下待最小化的平方是 $c\|\nabla u+\Gamma p/c\|_2^2$，所以 (16.2) 不要求 $p$ 本身是梯度。

**引理 16.1（各坐标投影的能量和）。** 对任一相的指示函数 $\chi$、相比例 $\theta=\int_Y\chi$ 及标准基 $e_j$，
$$
\sum_{j=1}^d\|\Gamma(\chi e_j)\|_2^2
=\theta(1-\theta).
\tag{16.3}
$$

**证明。** 对每个非零频率 $k\in\mathbb Z^d$，梯度投影的矩阵为 $P_k=k k^{\mathsf T}/|k|^2$。于是 $\sum_j |P_k e_j|^2=\operatorname{tr}P_k=1$。由 Parseval，左侧是 $\sum_{k\ne0}|\widehat\chi(k)|^2$，即 $\|\chi\|_2^2-|\langle\chi\rangle|^2=\theta-\theta^2$。单个方向的投影能量可能随图样变化；能消去几何细节的是这些方向的和。

## 16.2　两次选参考材料，给出相反方向的不等式

**定理 16.2（两相标量导热的 Hashin–Shtrikman 迹界）。** 记 $\bar a_*=\operatorname{tr}(A_*)/d$。则
$$
a_1+\frac{\theta_2}{\Delta^{-1}+\theta_1/(d a_1)}
\ \le\ \bar a_*\ \le\
a_2-\frac{\theta_1}{\Delta^{-1}-\theta_2/(d a_2)}.
\tag{16.4}
$$
右侧分母为正。若 $A_*=a_*I$，两边就夹住标量 $a_*$。在各向异性情形，(16.4) 对应的是迹，不是一条对每个方向都成立的同一标量界。

**证明。** 先取 $c=a_1$，只在第二相选择 $p$。对所有向量 $v$，有点态不等式
$$
a|v|^2\ge a_1|v|^2+2p\cdot v-\Delta^{-1}|p|^2 .
$$
在第二相，两边的差为 $\Delta|v-p/\Delta|^2$；在第一相 $p=0$，原式相等。置 $v=e_j+\nabla u$、$p=t\chi_2 e_j$，再用 (16.2) 最小化；像这样分别为各个方向取试探场并将结果求平均。由 (16.3) 得
$$
\bar a_*\ge a_1+2t\theta_2
 -t^2\theta_2\bigl(\Delta^{-1}+\theta_1/(d a_1)\bigr).
$$
对任意实数 $t$ 都成立，最大值取在 $t=(\Delta^{-1}+\theta_1/(d a_1))^{-1}$，得到下界。

上界取 $c=a_2$，只在第一相选 $p$。此时有
$$
a|v|^2\le a_2|v|^2+2p\cdot v+\Delta^{-1}|p|^2 ,
$$
因为右侧和左侧的差在第一相是 $\Delta|v+p/\Delta|^2$，在第二相为零。取 $p=t\chi_1e_j$，同样用 (16.2) 并平均，得
$$
\bar a_*\le a_2+2t\theta_1+
 t^2\theta_1\bigl(\Delta^{-1}-\theta_2/(d a_2)\bigr).
$$
因 $\Delta<a_2$、$\theta_2/d\le1$，二次项括号为正。取 $t=-(\Delta^{-1}-\theta_2/(d a_2))^{-1}$ 便得上界。两个方向的证明都只对明示的试探场估值，再对正确子取下确界；过程中没有交换极小与极大。

**例 16.3（与两种平均比较）。** 在二维且两相等量时，若 $a_1=1,a_2=4$，则调和与算术平均分别为 $8/5$ 和 $5/2$，而 (16.4) 把迹平均夹在 $13/7$ 和 $28/13$ 之间。[上一章](15_planar_flux_duality_and_self_dual_checkerboards.md)的自对偶棋盘有效值为 $2$，落在这个区间内；一份层状材料则可以有某个导热方向低于 $13/7$，但它的迹平均仍满足界。下一章构造真正能取到两个端点的各向同性材料图样。

## 习题

<div data-mb-exercise="ch16-ex01">

**习题 16.1。** 在二维周期胞取 $p(y)=e_1\cos(2\pi(y_1+y_2))$。求 $\Gamma p$ 及其平方范数，再对 $E=e_2,c=2$ 算 (16.2) 的最小值。

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2。** 若 $\chi_2$ 只依赖 $y_1$，计算 $\Gamma(\chi_2e_j)$（对 $j=1$ 和 $j\ne1$ 分别处理）。在下界证明中对每个方向分别优化，解释何时得到调和或算术平均，并用正确子核对这些方向的准确导热率。

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3。** 取 $d=3,a_1=1,a_2=5$，第二相体积分数 $\theta_2=1/4$。求 (16.4) 两端，并与调和平均及算术平均比较。

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4。** 证明 $d=1$ 时 (16.4) 的两端都退化为调和平均。若 $d>1$ 且两个相都出现，分别说明新下界为什么高于调和平均、新上界为什么低于算术平均。

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5。** 对二维等体积层状材料 $a_1=1,a_2=4$，写出 $A_*$ 的特征值与迹平均，验证为何不能把 (16.4) 解释成同样的逐方向界。

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
