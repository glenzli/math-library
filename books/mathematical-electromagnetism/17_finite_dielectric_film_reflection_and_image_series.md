# 第十七章　两道介电界面夹成薄层，镜像为什么变成一整列

上一章的一道平面只需要一个镜像电荷；若界面下面不是半无限材料，而是一层有厚度的薄膜，远处的另一道界面也会改变电势。关键是不同横向尺度走到薄层底部之前衰减的程度不一样。对靠近表面的点电荷，薄膜上表面可以几乎独占响应；对离得远的点电荷，隔着薄膜的底材反而可能决定力的方向。本章分解横向频率后解出这一反射，再把它重新拼成一列镜像源，比较何时存在力的符号反转。

## 17.1　把薄层底部写成上表面看到的通量

设区域 $z>0$、$-d<z<0$、$z<-d$ 的介电率分别为 $\varepsilon_1,\varepsilon_2,\varepsilon_3>0$，$d>0$。电荷 $Q$ 位于上区的 $(0,0,h)$，两界面都没有自由面电荷。对水平方向用正向傅里叶核 $e^{-i\xi\cdot x_\parallel}$，逆变换取系数 $(2\pi)^{-2}$。对固定 $k=|\xi|>0$，无源层上势的振幅 $u(z)$ 满足 $u''-k^2u=0$，并保持 $u$ 与 $\varepsilon u'$ 跨界面连续。可在通常的分布意义理解总势的横向变换；本文要积分的上区反射项在源点附近的逆变换绝对收敛。

下区在 $z\to-\infty$ 衰减，故薄层底部的通量变量 $F(z)=\varepsilon_2u'(z)/k$ 满足 $F(-d)=\varepsilon_3u(-d)$。用指数解直接从 $-d$ 传到 $0$：
$$
\binom{u(0)}{F(0)}
=\begin{pmatrix}
\cosh(kd)&\sinh(kd)/\varepsilon_2\\
\varepsilon_2\sinh(kd)&\cosh(kd)
\end{pmatrix}
\binom{u(-d)}{\varepsilon_3u(-d)}.
$$
于是上端通量准则为 $F(0)=\varepsilon_{\rm in}(k)u(0)$，其中
$$
\varepsilon_{\rm in}(k)=
\varepsilon_2
\frac{\varepsilon_3+\varepsilon_2\tanh(kd)}
{\varepsilon_2+\varepsilon_3\tanh(kd)} .
\tag{17.1}
$$
长横波 $kd\ll1$ 看到的这个比例趋向底材 $\varepsilon_3$，短横波 $kd\gg1$ 则趋向薄层 $\varepsilon_2$。它是静电通量与势的比值（已除以 $k$），不是电磁行波携带的能流。

## 17.2　波数反射系数与镜像级数

上区的直接势模态是 $Qe^{-k|z-h|}/(2\varepsilon_1 k)$，由一维点源处导数的跳跃决定。反射部分与 $e^{-k(z+h)}$ 成比例，写其系数相对于直接项为 $\mathcal R(k)$。在 $z=0$，总势振幅含因子 $1+\mathcal R$，向上导数则含 $k(1-\mathcal R)$。用 (17.1) 连续通量得
$$
\mathcal R(k)=\frac{\varepsilon_1-\varepsilon_{\rm in}(k)}
{\varepsilon_1+\varepsilon_{\rm in}(k)}
=\frac{\rho_{12}+\rho_{23}e^{-2kd}}
{1+\rho_{12}\rho_{23}e^{-2kd}},
\qquad
\rho_{ij}=\frac{\varepsilon_i-\varepsilon_j}{\varepsilon_i+\varepsilon_j}.
\tag{17.2}
$$
后一个等式将双曲正切改写成 $(1-e^{-2kd})/(1+e^{-2kd})$ 并整理分子、分母得到。因 $|\rho_{ij}|<1$，对所有 $k\ge0$ 可作绝对、一致收敛的几何级数展开：
$$
\mathcal R(k)=\rho_{12}
+(1-\rho_{12}^2)\rho_{23}\sum_{n=0}^\infty
(-\rho_{12}\rho_{23})^n e^{-2(n+1)kd}.
\tag{17.3}
$$
在反射振幅中乘 $e^{-2(n+1)kd}$，与把镜像从 $-h$ 下移到 $-h-2(n+1)d$ 完全相同，因为一维 Green 函数中正是深度差出现在指数里。于是一个镜像位于 $-h$，其电荷强度是 $\rho_{12}Q$；后续镜像位于 $-h-2(n+1)d$，强度是 (17.3) 对应系数乘 $Q$。受控的绝对系数和与源外距离允许逐项反演，或在源点附近逐项求导。这给的是上区的有效镜像表示，不把影子电荷当成下区的实际点源。

## 17.3　近距、远距与力的反号

在真源位置对反射势按观察点的 $z$ 求负梯度，再乘 $Q$。对水平方向做逆变换时，角变量积分给 $2\pi$，径向面积元为 $k\,dk$，于是法向力为
$$
F_z(h)=\frac{Q^2}{4\pi\varepsilon_1}\int_0^\infty
k \mathcal R(k)e^{-2kh}\,dk .
\tag{17.4}
$$
当 $\mathcal R(k)=\rho$ 为常数，积分为 $\rho/(4h^2)$，回到上一章。一般令 $u=2kh$，则
$$
h^2F_z(h)=\frac{Q^2}{16\pi\varepsilon_1}
\int_0^\infty u e^{-u}\,\mathcal R\!\left(\frac{u}{2h}\right)\,du .
\tag{17.5}
$$
因 $|\mathcal R|<1$，可用支配收敛。由 (17.2)，$h\downarrow0$ 时该式趋于 $Q^2\rho_{12}/(16\pi\varepsilon_1)$，而 $h\to\infty$ 时趋于 $Q^2\rho_{13}/(16\pi\varepsilon_1)$。在最后一步中，设 $k\downarrow0$，(17.1) 给 $\varepsilon_{\rm in}\to\varepsilon_3$。

如果 $\rho_{23}\ne0$，把 (17.2) 看成 $e^{-2kd}$ 的函数，导数符号恰为 $\rho_{23}$ 的符号，因为分母的平方为正、留下因子 $1-\rho_{12}^2$。在 (17.5) 中，固定 $u>0$ 时 $h$ 越大，该指数变量越大。因此对 $Q\ne0$，$h^2F_z$ 随 $h$ 严格单调。若近、远两极限异号，必且仅有一个使法向力为零的高度；至于零点提供的是竖直回复力还是竖直反推，要检查左右符号。该模型水平平移不变，不能从一个法向力的零点推出三维空间的束缚。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1（薄膜消失与薄膜很厚）。** 固定 $h$ 与三个介电率，分别令 $d\downarrow0$ 和 $d\to\infty$。通过 (17.4) 计算力的两个极限，不把 $k=0$ 的值错误地当作厚膜的全频率极限。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2（哪一道界面其实不存在）。** 分别讨论 $\varepsilon_2=\varepsilon_3$ 和 $\varepsilon_1=\varepsilon_2$，找出唯一剩下的镜像位置与 $F_z$。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3（前两次回来的影子有多强）。** 给 $\rho_{12}=1/3$、$\rho_{23}=-1/2$，列出前三个镜像的位置及电荷强度，求无限列的总镜像强度，并与 $\rho_{13}Q$ 对照。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4（近处推开，远处拉回）。** 令三个介电率的比为 $\varepsilon_1:\varepsilon_2:\varepsilon_3=2:1:4$。证明 $Q\ne0$ 时有唯一零力高度，判断微小的竖直位移会受到回复力还是被推得更远。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5（同样的上下介质，远处力更快变弱）。** 若 $\varepsilon_1=\varepsilon_3$，令 $\rho=\rho_{12}$。用 (17.2) 找 $k\downarrow0$ 的反射首项，并求 $h^3F_z(h)$ 在 $h\to\infty$ 时的极限。

</div>
