# 第三十一章　球面上的复直线为什么可能不能用一个全局单位向量描述

前两章给出仅依赖正交投影路径的平行输运，以及曲率在局部小闭环上的作用。如果只有一个局部标架，连接是一阶微分形式，曲率可以通过 Stokes 定理积分。但是对整个球面，一个秩一投影场可能并不存在全局连续光滑的单位向量标架。本章用两片半球标架和赤道上的相位过渡函数说明这个障碍，证明曲率积分除以 $2\pi\mathrm i$ 是整数，并计算一个具体的二维复空间中的秩一投影场。这里使用抽象复线束的数学结构，不需要选定任何物理实现。

## 31.1　秩一投影的局部连接和全局曲率

令 $P:S^2\to\mathbb C^{N\times N}$ 为 $C^3$ 的秩一正交投影场，球面采用外法向导出的正向。在任意局部坐标内可取单位列 $v$ 使 $P=vv^*$。用微分形式记连接
$$
 \mathcal A=v^*dv=(v^*v_x)dx+(v^*v_y)dy.
$$
它取纯虚值，因为从 $v^*v=1$ 求微分得 $(v^*dv)^*=-v^*dv$。秩一的曲率交换子消失，所以
$$
 \mathcal F=d\mathcal A
 =v^*[P_x,P_y]v\,dx\wedge dy
 =\operatorname{tr}(P[P_x,P_y])\,dx\wedge dy .
 \tag{31.1}
$$
这里 $dx\wedge dy$ 表示带方向的面积二形式。由定理30.1，若 $v$ 在重叠区域换成 $\widetilde v=vg$、$g$ 取值于单位圆，则
$\widetilde{\mathcal A}=\mathcal A+\bar g\,dg$，
而 $\widetilde{\mathcal F}=\mathcal F$。故 $\mathcal F$ 是全局定义的纯虚二形式。它在不同局部坐标下按二形式规则变换；也可直接写成 $\operatorname{tr}(P\,dP\wedge dP)$，其中矩阵微分形式相乘的坐标系数为 $[P_x,P_y]$。

对一条完全落在一个标架内的闭路径，由 (29.7) 或坐标方程，
$$
 \mathcal H_\Gamma=\exp\left(-\oint_\Gamma\mathcal A\right).
 \tag{31.2}
$$
若路径是同一标架定义区域内的有向曲面 $R$ 的边界，Stokes 定理给 $\mathcal H_\Gamma=\exp(-\int_R\mathcal F)$。局部结果并不保证能把 $\mathcal A$ 延拓为整个球面上的一个一形式。

## 31.2　两片标架与赤道上的相位绕数

取北闭半球 $D_N$、南闭半球 $D_S$，各自包含其边界赤道。每片可在略微扩大的开区域内选择至少 $C^2$ 的标架。一个构造是把不含对极的坐标图视为平面（例如球极投影），从图中中心沿直线径向路径将初始单位列通过第29章的投影平行输运。投影路径和生成元 $[P',P]$ 至少两次连续可微地依赖终点坐标；线性常微分方程解对参数至少 $C^2$，给可用的局部单位列，并且由交织关系落在每个终点的投影像内。

记两个标架为 $v_N,v_S$。在赤道上它们表示同一条一维复直线，所以
$$
 v_S=v_N g,\qquad g=v_N^*v_S,\quad |g|=1.
 \tag{31.3}
$$
取赤道沿经度 $\phi$ 从零到 $2\pi$ 为正向（即北半球的边界方向），$g(\phi)$ 是单位圆上的闭曲线。

**引理 31.1（相位的整数绕数）。** 对任意 $C^1$ 闭曲线 $g:[0,2\pi]\to\mathbb T$，定义
$$
 \operatorname{wind}(g)=\frac1{2\pi\mathrm i}
             \int_0^{2\pi}\bar g(\phi)g'(\phi)d\phi.
 \tag{31.4}
$$
该数为整数。

**证明。** 因 $|g|^2=1$，$\bar gg'$ 纯虚，令
$\chi(\phi)=\chi_0+(1/\mathrm i)\int_0^\phi\bar gg'\,du$，
其中 $\chi_0$ 是 $g(0)$ 的任意实相位，即 $e^{\mathrm i\chi_0}=g(0)$。直接求导可得 $d(e^{-\mathrm i\chi}g)/d\phi=0$，且初值一，故 $g=e^{\mathrm i\chi}$。闭合条件给 $e^{\mathrm i(\chi(2\pi)-\chi(0))}=1$，因此差值是 $2\pi$ 的整数倍；由定义 (31.4) 即为该整数。证毕。

注意连续角度函数 $\chi$ 在参数区间内总能选择，但未必在首尾取相同实数；它们的差值正反映相位绕圆周的次数。

## 31.3　曲率的全局整数以及全局标架的障碍

**定理 31.2（秩一球面投影的曲率积分整数）。** 定义
$$
 C(P)=\frac1{2\pi\mathrm i}\int_{S^2}\mathcal F.
 \tag{31.5}
$$
则
$$
 C(P)=-\operatorname{wind}(g)\in\mathbb Z
 \tag{31.6}
$$
其中 $g$ 按 (31.3) 具体约定为南标架相对于北标架的相位。若有全局光滑单位列 $v$ 满足 $P=vv^*$，则 $C(P)=0$。因此 $C(P)\ne0$ 足以阻止全局光滑标架。

**证明。** 在两个半球中分别令 $\mathcal A_N=v_N^*dv_N$、$\mathcal A_S=v_S^*dv_S$，曲率均为该连接的外微分。北半球的边界按经度正向，南半球的边界按相反方向。对两片分别使用 Stokes 后相加得
$$
 \int_{S^2}\mathcal F
 =\oint_{\text{赤道}}(\mathcal A_N-\mathcal A_S).
$$
在赤道上由 (31.3) 的微分，
$\mathcal A_S=\mathcal A_N+\bar g\,dg$。
代入得 $\int_{S^2}\mathcal F=-\oint\bar g\,dg$，由引理31.1即得整数公式。它由全局曲率定义，只依赖投影与球面取向，不依赖具体标架的选择。

若有全局光滑单位列，则 $\mathcal A=v^*dv$ 在整个球面定义，$\mathcal F=d\mathcal A$，因为球面无边界，Stokes 定理给 $\int_{S^2}\mathcal F=0$。故 $C(P)=0$，得所需障碍。证毕。

我们把 (31.5) 的符号约定固定下来，称其为本投影连接的第一 Chern 整数。若换用相反连接符号、相反取向或对过渡函数采取相反约定，文献里的符号可能相反；是否非零及其绝对值不是这种符号选择造成的。本章暂不证明 $C(P)=0$ 时存在全局标架的完整逆命题。

## 31.4　显式投影场：两片标架不能同时消除

以 $(\theta,\phi)$ 为球面极角、经度，$0<\theta<\pi$，取正向二形式 $\sin\theta\,d\theta\wedge d\phi$。在 $\mathbb C^2$ 中给定
$$
 P(\theta,\phi)=
 \begin{pmatrix}
 (1+\cos\theta)/2 & \tfrac12e^{-\mathrm i\phi}\sin\theta\\
 \tfrac12e^{\mathrm i\phi}\sin\theta &(1-\cos\theta)/2
 \end{pmatrix}.
 \tag{31.7}
$$
这里非对角元是 $\frac12e^{\mp\mathrm i\phi}\sin\theta$。将球面笛卡尔坐标写为 $(X,Y,Z)$，使 $X+\mathrm iY=e^{\mathrm i\phi}\sin\theta$、$Z=\cos\theta$，可知各条目在两个极点也光滑。矩阵显然自伴、迹一，因 $X^2+Y^2+Z^2=1$ 有行列式零，故特征值为零、一，确为秩一投影。

在不含南极的区域取
$$
 v_N=\begin{pmatrix}\cos(\theta/2)\\e^{\mathrm i\phi}\sin(\theta/2)\end{pmatrix},
$$
在不含北极区域取
$$
 v_S=\begin{pmatrix}e^{-\mathrm i\phi}\cos(\theta/2)\\\sin(\theta/2)\end{pmatrix}.
$$
两者都满足 $vv^*=P$，且在各自包含的极点光滑。例如 $v_N$ 的第二个分量可写 $(X+\mathrm iY)/\sqrt{2(1+Z)}$、第一个分量是 $\sqrt{(1+Z)/2}$，所以在北极没有相位坐标的奇异性；同理 $v_S$ 第一分量为 $(X-\mathrm iY)/\sqrt{2(1-Z)}$。在重叠带中 $v_S=e^{-\mathrm i\phi}v_N$。

直接求微分得
$$
 \mathcal A_N=\frac{\mathrm i}{2}(1-\cos\theta)d\phi,
 \qquad
 \mathcal A_S=-\frac{\mathrm i}{2}(1+\cos\theta)d\phi .
$$
它们相差 $-\mathrm i\,d\phi$，正对应过渡相位 $g=e^{-\mathrm i\phi}$。外微分给
$$
 \mathcal F=\frac{\mathrm i}2\sin\theta\,d\theta\wedge d\phi,
 \quad
 C(P)=\frac1{2\pi\mathrm i}\frac{\mathrm i}2
              \int_0^{2\pi}d\phi\int_0^\pi\sin\theta\,d\theta
 =1 .
 \tag{31.8}
$$
也可由 $g=e^{-\mathrm i\phi}$ 的绕数 $-1$ 直接用 (31.6) 推出。这意味着 (31.7) 是一个全局光滑投影，但其像线束不能用一个全局光滑单位列描述。

对于固定极角 $\theta_0<\pi$ 的纬圈，用北标架有
$$
 \mathcal H_{\theta_0}
 =\exp(-\mathrm i\pi(1-\cos\theta_0)),
$$
与第29章的直接计算相同。也可以把它理解为该纬圈北侧帽的曲率积分取负指数；南侧反向帽的结果与它之差是整体球面的 $2\pi\mathrm i$，指数化后相同。这里整数恰好消除了两种张成曲面选择的相位歧义。

## 31.5　连续变形无法改变该整数

**推论 31.3（秩一光滑投影的变形不变量）。** 设 $P_t$（$0\le t\le1$）是一族 $S^2$ 上秩一正交投影，关于 $(t,p)$ 连续，球面方向的一阶导数共同连续，且每个固定 $t$ 的投影是 $C^3$。则 $C(P_t)$ 与 $t$ 无关。

**证明。** 在有限多个局部坐标及相容分割下，(31.1) 的曲率由 $P_t$ 及两个一阶偏导的矩阵乘积、差、迹给出。由共同连续及球面紧致性，各坐标分片上的积分随 $t$ 连续（可用一致连续或支配收敛）；因此 $C(P_t)$ 是连续函数。定理31.2表明其每个值都是整数，而连通区间上的整数值连续函数必为常数。证毕。

常投影的曲率为零，故具体投影 (31.7) 不能在上述连续保持秩一、具有指定光滑性的类别中变形成一个常投影。这个障碍是数学结构的全局性质，并不需要沿某个具体演化去计算全部向量轨迹。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　相位过渡的符号。** 设赤道过渡函数 $v_S=v_Ne^{\mathrm i m\phi}$，整数 $m$。求 (31.5) 中 $C(P)$ 的值。若球面取向反转，值怎样改变？

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　极点的光滑性。** 对 (31.7) 的南标架，用 $(X,Y,Z)$ 直接写成避开北极的表达式，并验证其单位范数及在南极的连续光滑延拓。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　球冠的相位。** 取 (31.7) 中纬圈 $\theta_0=\pi/3$，计算以北球冠和以负向南球冠表示的曲率积分，比较二者产生的返回因子。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　逐项复共轭改变整数符号。** 给任意秩一光滑投影 $P$，定义 $\widetilde P=\overline P$。证明 $\widetilde P$ 仍是秩一正交投影，且 $C(\widetilde P)=-C(P)$。对于 (31.7)，求 $\widetilde P$ 的整数。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　全局相位旋转不能改写整数。** 如果 $P_t=U_tP_0U_t^*$，其中 $U_t\in U(N)$ 与球面坐标无关、随 $t$ 光滑变化，证明 $\mathcal F_t=\mathcal F_0$。说明若 $C(P_0)=1$，能否通过这样的变换得到常投影。

</div>

[查看本章题解](SOLUTIONS.md#第三十一章)
