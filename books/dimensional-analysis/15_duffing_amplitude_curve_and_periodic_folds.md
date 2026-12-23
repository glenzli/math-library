# 第十五章　振幅会反过来调频：弱 Duffing 响应的三条支路

上一章同样的外力只选出一个线性稳态。加入微弱的立方回复力后，振幅本身也会改变有效的失谐：小振幅感受到一个频差，大振幅感受到另一个。外力不变，也可能有三种合拍的振幅，其中有的会把小扰动拉回来，有的会把它推开。本章先从旋转坐标的周期平均得到一条可计算的振幅曲线，再使用真正的一周期映射，分别验证远离折叠的周期解与折叠附近的两支合并，不把一个代数近似当成完整周期图。

## 15.1 平均方程的失谐取决于振幅平方

考虑第十四章的模型加上立方回复项，
$$
q''+2\epsilon\gamma q'+(1+\epsilon d)q+\epsilon\alpha q^3
=\epsilon F\cos t,\qquad \gamma>0,\ F>0.
$$
$\gamma,d,\alpha,F$ 固定，$\epsilon$ 足够小；只在固定有界的振幅邻域内作扰动。用第十四章的旋转坐标 $z=(A,B)^\top$，记 $s=A^2+B^2$ 及 $c=3\alpha/4$。

**命题 15.1（平均振幅响应）。** 在慢时间 $\tau=\epsilon t$，平均方程为
$$
\frac{dA}{d\tau}=-\gamma A+\tfrac12(d+cs)B,\qquad
\frac{dB}{d\tau}=-\gamma B-\tfrac12(d+cs)A+\tfrac F2.
$$
它的平衡点和响应式的正根一一对应：
$$
F^2=H(s),\qquad H(s)=s\big[(d+cs)^2+4\gamma^2\big],\qquad s>0.
$$
给定该根，令 $u=d+cs$，平衡相位由 $A=Fu/(u^2+4\gamma^2)$、$B=2\gamma F/(u^2+4\gamma^2)$ 决定。

**证明。** 把扰动力除以 $\epsilon$ 后，立方项为 $-\alpha q^3$，它在旋转坐标中给 $\alpha q^3\sin t$、$-\alpha q^3\cos t$。在固定 $A,B$ 下，$q=A\cos t+B\sin t$，其立方在驱动频率上的正交分量为 $(3/4)s(A\cos t+B\sin t)$（由 $\cos^3t=(3\cos t+\cos 3t)/4$ 后作相位旋转）。故周期均值由 $\langle q^3\cos t\rangle=3sA/8$ 与 $\langle q^3\sin t\rangle=3sB/8$ 给出。再加上线性部分，得到平均方程。在任意给定 $s$ 下令两导数为零，解线性系统得到两个分量；平方求和等价于 $F^2=H(s)$。反之任一正根给出的分量平方和确是 $s$，所以代回为真实的平均平衡点。

若把 $u=d+cs$ 看成失谐，公式就是线性响应公式，只是现在还要满足 $s$ 与输出相符的自洽条件。第三谐波属于原响应的另一部分，平均方程没有断言它精确为零。

## 15.2 三条支路中，哪一条是鞍型

**定理 15.2（平均支路的转折和线性稳定）。** 平衡点的 Jacobian 的迹为 $-2\gamma$、行列式为 $H'(s)/4$。因此在 $H'(s)>0$ 时它线性渐近稳定；在 $H'(s)<0$ 时为鞍点。若 $c\ne0$，$H$ 在正轴上有两个非退化转折的充要条件是
$$
dc<0,\qquad |d|>2\sqrt3\,\gamma .
$$
此时从小到大记两临界点为 $s_1,s_2$，则 $H(s_2)<F^2<H(s_1)$ 时有三个正根，按照振幅从小到大分别是稳定、鞍型、稳定。

**证明。** 令 $J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$。在平衡点 $z$ 处，平均场导数是 $-\gamma I+(u/2)J+c(Jz)z^\top$。在正交基 $(z/\sqrt s,Jz/\sqrt s)$ 中，矩阵写作
$$
\begin{pmatrix}
-\gamma&-u/2\\(u+2cs)/2&-\gamma
\end{pmatrix}.
$$
其迹为 $-2\gamma$，而行列式为 $\gamma^2+u(u+2cs)/4=H'(s)/4$。负迹、正行列式使两个特征值的实部都负；负行列式使实特征值异号。再看
$$
H'(s)=3c^2s^2+4dcs+d^2+4\gamma^2.
$$
两个不同实根要求其判别式 $4c^2(d^2-12\gamma^2)$ 为正，两根乘积正，和为 $-4dc/(3c^2)$，故两者都正恰需所列不等式。$H$ 从 $H(0)=0$ 出发，先增、后减、再增且趋于无穷，因此在两个转折高度之间有三根，并由导数符号判定稳定性。

**例题 15.3（三个正根都可手算）。** 取 $\gamma=1/2,\ d=-4,\ c=1,\ F=\sqrt{10}$。求平均方程的三个稳态并分类。

**解。** $H(s)=s[(s-4)^2+1]$，所以 $H(s)-10=(s-1)(s-2)(s-5)$。平方振幅依次为 $1,2,5$，对应 $H'$ 的值为 $4,-3,12$。因此中间稳态是鞍点，外侧两个稳定。相位可由 $u=s-4$ 代入上节公式核对；例如最大幅支的 $A$、$B$ 都为 $\sqrt{10}/2$，其平方和为 $5$。

## 15.3 原方程上的周期解与真正折叠

令 $\mathcal P_\epsilon(z,F)$ 是固定初始驱动相位 $t=0$ 后，旋转坐标经过一周期的返回映射。因为旋转矩阵在 $2\pi$ 处重新为单位阵，固定点正对应原方程的一个同周期响应。

**定理 15.4（周期响应和非退化折叠保持）。** 固定 $\gamma,d,\alpha$。在任一正根 $s$ 处，如果 $H'(s)\ne0$，当 $\epsilon>0$ 充分小时，其附近有唯一的同驱动周期响应，快时间一周期上它和相应首谐波之差为 $O(\epsilon)$，其局部稳定性与定理 15.2 的分类一致。若在 $s_\circ>0$ 处 $H'(s_\circ)=0$、$H''(s_\circ)\ne0$，以驱动力幅 $F$ 为参数，原系统固定点曲线在 $F=\sqrt{H(s_\circ)}+O(\epsilon)$ 处有一条局部非退化折叠。折叠附近有一侧两条、另一侧无局部周期支；这不是对全相平面上所有可能周期解的分类。

**证明。** 精确旋转方程写成 $z'=\epsilon f(t,z,F)$，其中 $f$ 光滑且 $2\pi$ 周期。对一圈积分，
$$
G_\epsilon(z,F)=\frac{\mathcal P_\epsilon(z,F)-z}{2\pi\epsilon}
\quad\text{在 }\epsilon=0\text{ 处光滑延拓为}\quad
G_0(z,F)=\overline f(z,F).
$$
确切地，右边的商等于 $f$ 沿初值为 $z$ 的轨线在一圈内的平均。轨线在一圈内从 $z$ 挪动 $O(\epsilon)$；在所考察的固定有界邻域内，常微分方程解对参数和初值光滑，故一圈积分给 $G_\epsilon=\overline f+O(\epsilon)$ 及所需的局部导数估计。将它视为固定点方程。若 $H'(s)\ne0$，定理 15.2 给 $D_zG_0$ 可逆，隐函数定理给附近唯一的 $z_\epsilon=z_0+O(\epsilon)$。又
$$
D_z\mathcal P_\epsilon(z_\epsilon,F)=I+2\pi\epsilon\,D_zG_\epsilon(z_\epsilon,F).
$$
$D_zG_\epsilon$ 的特征值趋于平均场 Jacobian 的特征值。对具有严格负实部的特征值 $\xi_\epsilon$，$|1+2\pi\epsilon\xi_\epsilon|^2=1+4\pi\epsilon\operatorname{Re}\xi_\epsilon+O(\epsilon^2)<1$，故周期响应局部渐近稳定；鞍型时一条乘子在单位圆外而另一条在内。固定点附近走一圈仅挪 $O(\epsilon)$，用旋转矩阵重建即可核对首谐波误差。

在折叠处，按半径 $r=\sqrt s$ 作参数，近旁写 $z=r(\cos\phi,\sin\phi)^\top$。先把方程 $G_\epsilon(z,F)=0$ 对未知量 $(\phi,F)$ 求解。对 $\epsilon=0$，令 $M=-\gamma I+(u/2)J$，平衡满足 $Mz=-(0,F/2)^\top$。角向导数用 $\partial_\phi z=-Jz$，且 $M$ 与 $J$ 交换，故 $\partial_\phi G_0=-JMz=(F/2,0)^\top$；另有 $\partial_FG_0=(0,1/2)^\top$。在折叠处 $F>0$，二者线性无关。因此隐函数定理给出该邻域的完整固定点曲线 $F=F_\epsilon(r),\ \phi=\phi_\epsilon(r)$，平滑依赖 $\epsilon$。对 $\epsilon=0$，$F_0(r)=\sqrt{H(r^2)}$，在 $r_\circ=\sqrt{s_\circ}$ 有 $F_0'(r_\circ)=0$ 以及 $F_0''(r_\circ)=2r_\circ^2 H''(s_\circ)/F_0(r_\circ)\ne0$。再次用隐函数定理解 $F_\epsilon'(r)=0$，得 $r=r_\circ+O(\epsilon)$，且二阶导保持非零。因此局部严格极值与两条分支的合并真实存在。

这里区分了首阶振幅曲线、真实周期支、以及折叠两端缓慢扫参时的动态过程。最后一个过程需要再加入参数变化率，不能直接从两个静态折叠断言精确跳转时刻。用更多谐波延拓周期响应的数值方法可参见 [Cochelin 与 Vergez 的研究](https://arxiv.org/abs/0808.3839)。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**习题 15.1。** 不使用幅相旋转，直接展开 $(A\cos t+B\sin t)^3$，算它分别乘 $\cos t$、$\sin t$ 的周期均值。

</div>

<div data-mb-exercise="ch15-ex02">

**习题 15.2。** 同时将 $d,c$ 改为 $-d,-c$。比较平均振幅曲线、两个相位分量与 Jacobian 的迹和行列式。能否据此断言两个原非线性系统精确的周期解幅值相同？

</div>

<div data-mb-exercise="ch15-ex03">

**习题 15.3。** 设 $d=0$、$\alpha\ne0$、$\gamma>0$。证明平均问题对每个 $F>0$ 只有一个正根且稳定；又证明原方程不可能有形如 $r\cos(t-\phi)$、$r>0$ 的精确纯基频解。

</div>

<div data-mb-exercise="ch15-ex04">

**习题 15.4。** 对例 15.3，保持 $\gamma,d,c$，把 $F$ 作参数。求两个平均折叠的位置 $s$，判断哪个对应关于半径的局部最大值、哪个对应局部最小值，并给出真折叠对应的外力幅值到主阶。

</div>

<div data-mb-exercise="ch15-ex05">

**习题 15.5。** 取 $\gamma=\sqrt3/2,d=-3,c=1$，写出 $H(s)$ 的平移立方形式。证明没有一个非零宽度区间有三个平衡点，并说明为什么本章非退化折叠定理不能直接处理导数消失的点。

</div>
