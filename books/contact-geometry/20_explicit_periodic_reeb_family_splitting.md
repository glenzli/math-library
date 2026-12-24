# 第二十章　一整圈周期 Reeb 轨道，怎样只留下两个

在[上一章](19_toric_contact_forms_and_reeb_periods.md)的模型里，一个有理斜率层上可能有一整圈同周期的闭轨道。轻微破坏平移对称性以后，往往不再有这样一个连续族。这里选一份能从头算完的局部模型：一处成为椭圆型的闭轨道，一处成为双曲型的闭轨道。除了定位它们，还要排除同一个小带内其他只绕一周的闭轨道。

## 20.1 把 Reeb 方程改成一个平面返回问题

取 $x,y$ 均模一，$z\in(-d,d)$。设 $\sigma>0$，并令
$$
F(y,z)=1+\epsilon\cos(2\pi y)-\frac{\sigma}{2}z^2,\qquad
\alpha_\epsilon=F\,dx+z\,dy .
$$
下面取 $0\le\epsilon<1$。设 $D=F-zF_z$，即
$$
D=1+\epsilon\cos(2\pi y)+\frac{\sigma}{2}z^2>0.
$$

**命题 20.1（局部接触流与返回方程）。** $\alpha_\epsilon$ 是接触形式，且
$$
\alpha_\epsilon\wedge d\alpha_\epsilon=-D\,dx\wedge dy\wedge dz,\qquad
R=\frac{\partial_x-F_z\partial_y+F_y\partial_z}{D}.
\tag{20.1}
$$
使 $x$ 沿提升到实线的坐标增加一，截面 $(y,z)$ 的返回图由下式的时间一流给出（前提是轨道没有离开这个局部带）：
$$
\frac{dy}{dx}=-F_z=\sigma z,\qquad
\frac{dz}{dx}=F_y=-2\pi\epsilon\sin(2\pi y).
\tag{20.2}
$$

**证明。** 直接计算 $d\alpha_\epsilon=F_y dy\wedge dx+F_z dz\wedge dx+dz\wedge dy$。对 $R=a\partial_x+b\partial_y+c\partial_z$，由缩并的 $dz,dy$ 系数分别为零，得到 $b=-F_z a,c=F_y a$；代入 $dx$ 系数也为零。归一化 $\alpha_\epsilon(R)=1$ 给 $a=1/D$。因 $D>0$，$x$ 严格增加，可以用作新时间，除以 $a$ 得（20.2）。截面的轨迹保持 $F$，因为两个乘积 $F_y(-F_z)$ 与 $F_zF_y$ 正好抵消；它还保持面积，因为右端散度 $-\partial_yF_z+\partial_zF_y=0$。

这个变换不说实际 Reeb 时间等于 $x$；若一条轨道回到截面，原时间须沿轨道积分 $D\,dx$。在 $\epsilon=0$ 时，$z$ 不变，$P(y,z)=(y+\sigma z,z)$。其中 $z=0$ 是整个周期族；其返回导数为非平凡剪切，特征值均为一。所谓非退化闭轨道，正是要求截面返回导数没有特征值一。

## 20.2 排除其他一次穿越的小周期运动

**定理 20.2（恰有两个一次回返轨道）。** 设
$$
0<\epsilon<1,\qquad \sigma d<1,\qquad \sigma\epsilon<1/4 .
$$
在局部带内，Reeb 轨道沿 $x$ 恰绕一周便闭合，当且仅当它是
$$
(y,z)=(0,0)\qquad\text{或}\qquad(y,z)=(1/2,0)
$$
对应的两条轨道。它们的 Reeb 周期分别为 $1+\epsilon$ 和 $1-\epsilon$，且都非退化：第一条是椭圆型，第二条是双曲型。

**证明。** 设一条轨道完全留在局部带并在 $x$ 增加一后闭合。把 $y$ 沿轨道提升为实函数。它在一周内的变化是整数，但（20.2）给 $|y(1)-y(0)|\le\sigma d<1$，所以这个变化为零。$z$ 也回到原位，故实提升 $y(x)$ 及其导数可按周期一延拓。微分（20.2）得 $y''=\sigma F_y(y,z)$，右侧在此模型中与 $z$ 无关。记 $\bar y=\int_0^1 y(x)\,dx$。分部积分并减掉常量 $F_y(\bar y,0)$，得到
$$
\begin{aligned}
\int_0^1 |y'|^2\,dx
&=-\sigma\int_0^1(y-\bar y)\big(F_y(y,0)-F_y(\bar y,0)\big)\,dx\\
&\le \sigma(2\pi)^2\epsilon\int_0^1 |y-\bar y|^2\,dx .
\end{aligned}
$$
周期一的零均值 Poincaré 不等式给反向下界 $(2\pi)^2\int |y-\bar y|^2$（由非零 Fourier 频率读出），所以 $\sigma\epsilon<1$ 时只能 $y=\bar y$。第一条方程再给 $z=0$，第二条要求 $\sin(2\pi y)=0$，故只有所列两处。反过来，这两处为截面定点，沿其 $D=F(y,0)=1\pm\epsilon$；对 $x$ 积分一周就是所列周期，且因为 $x$ 严格增，它们不能以更短时间绕回初点。

在线性化（20.2）时，两个定点的截面向量场导数分别是
$$
A_+=\begin{pmatrix}0&\sigma\\-(2\pi)^2\epsilon&0\end{pmatrix},
\qquad
A_-=\begin{pmatrix}0&\sigma\\(2\pi)^2\epsilon&0\end{pmatrix}.
$$
时间一图的导数为 $\exp(A_\pm)$，所以第一个的乘子为 $\exp(\pm2\pi i\sqrt{\sigma\epsilon})$、第二个为 $\exp(\pm2\pi\sqrt{\sigma\epsilon})$。在参数范围内，前一对在单位圆上且非实，后一对为不等于一的正实互逆数；两处均没有乘子一。这给出所称的椭圆型与双曲型。

只要能在一次回返中将 $y$ 提升为周期实函数，Poincaré 不等式就能排除别的周期一摆动；前一个小带条件正是为了排除绕 $y$ 的整数位移。这一结果没有排除绕 $x$ 多周才闭合的轨道，也不把局部模型中两个显式定点误当作某个全局接触流的全部闭轨道。

## 习题

<div data-mb-exercise="ch20-ex01">

**习题 20.1。** 直接将（20.1）的分子代入 $\iota_Rd\alpha_\epsilon=0$，核对三个坐标系数；然后用（20.2）独立证明 $F$ 沿截面流不变。

</div>

<div data-mb-exercise="ch20-ex02">

**习题 20.2。** 令 $\epsilon=0$，仍有 $\sigma d<1$。求所有一次回返的闭轨道及它们的周期；计算返回导数的特征空间，解释为何这一圈都不满足非退化条件。

</div>

<div data-mb-exercise="ch20-ex03">

**习题 20.3。** 取 $\sigma=1,\epsilon=1/16$，并选 $d<1$。给出两条一次回返闭轨道的 Reeb 周期和截面乘子。周期较长的一条是哪一种类型？

</div>

<div data-mb-exercise="ch20-ex04">

**习题 20.4。** 给一个正整数 $k$。若进一步有 $k\sigma d<1$ 和 $k^2\sigma\epsilon<1$，证明在局部带内，任何 $x$ 增加 $k$ 后闭合的轨道都只能是上述定点轨道的 $k$ 次覆盖。使用周期 $k$ 的 Poincaré 常数。

</div>

<div data-mb-exercise="ch20-ex05">

**习题 20.5。** 将 $F$ 中的余弦换成任一光滑周期函数 $V(y)$，即 $F=1+\epsilon V(y)-\sigma z^2/2$。假设 $1+\epsilon V>0$、$\epsilon>0$、$\sigma d<1$，且 $\sigma\epsilon\|V''\|_\infty<\pi^2$。证明每个非退化临界点各给一条非退化一次回返轨道，并说明极大、极小各是什么类型。还会不会有不是由临界点给出的该类轨道？

</div>

[查看本章题解](SOLUTIONS.md#第二十章)
