# 第六章　接触型超曲面与周期 Reeb 轨道

一个能量面是奇数维的，辛形式限制上去必退化。这并不是丢掉了全部动力学：如果能从附近的辛空间找到一根合适的横向向量，辛形式的一条原始一形式会在能量面上变成接触形式。原来退化的那个方向仍能找回来，而且 Reeb 条件规定了沿它走得多快。

本章先算这个速度，再用同一条公式处理两种例子：单位余切球面上的测地线，以及复二维椭球面上能够闭合的旋转。

## 6.1 横向 Liouville 场决定速度

设 $(W^{2m},\omega)$ 是辛流形，在嵌入超曲面 $\Sigma$ 的邻域内给定一形式 $\lambda$，满足 $\omega=d\lambda$。由非退化性，存在唯一光滑向量场 $Y$ 使
$$
\iota_Y\omega=\lambda.
\tag{6.1}
$$
它称为 $\lambda$ 对应的 **Liouville 场**；由 Cartan 公式有 $\mathcal L_Y\omega=\omega$。记 $\alpha=\lambda|_{T\Sigma}$。若 $Y$ 处处横截 $\Sigma$，则称这个带 $\lambda$ 的超曲面为接触型。这个条件和 $\lambda$ 有关，不是任取同一 $\omega$ 的原始形式都必然成立。

**命题 6.1（接触判别与 Reeb 归一化）。** 对上面的 $\Sigma,Y,\lambda$，$\alpha$ 是接触形式，当且仅当 $Y$ 横截 $\Sigma$。若 $\Sigma$ 还是函数 $F$ 的正则水平集，定义 $V_F$ 满足
$$
\iota_{V_F}\omega=-dF.
$$
这是第四章所用约定下，辛 Hamilton 函数 $-F$ 的向量场。在接触型的假设下，
$$
R_\alpha=\left.\frac{V_F}{dF(Y)}\right|_\Sigma .
\tag{6.2}
$$

**证明。** 收缩满足楔积法则，给出 $\iota_Y(\omega^m)=m\lambda\wedge\omega^{m-1}$。在 $\Sigma$ 上限制后，右端为 $m\alpha\wedge(d\alpha)^{m-1}$。左端是把体积形式 $\omega^m$ 的第一格填入 $Y$，其余格填任意一组 $T\Sigma$ 的基，非零正好等价于 $Y$ 不在 $T\Sigma$。这证明第一个断言。

由交替性，$dF(V_F)=-\omega(V_F,V_F)=0$，所以 $V_F$ 沿 $\Sigma$ 相切。若 $v\in T\Sigma$，则 $d\alpha(V_F,v)=\omega(V_F,v)=-dF(v)=0$。又
$$
\alpha(V_F)=\omega(Y,V_F)=dF(Y),
$$
而横截性保证最后一项不为零。除以该项便满足 Reeb 场的两个定义条件。

设 $\chi_s$ 是 $Y$ 的局部流。因为 $\lambda(Y)=\omega(Y,Y)=0$，Cartan 公式给 $\mathcal L_Y\lambda=\lambda$，从而 $\chi_s^*\lambda=e^s\lambda$。在沿 $\Sigma$ 的流坐标 $\Xi(s,x)=\chi_s(x)$ 中，
$$
\Xi^*\lambda=e^s\alpha.
\tag{6.3}
$$
这个式子在 $\partial_s$ 上也成立，因为 $\lambda(Y)=0$。横截性使 $\Xi$ 在每个 $(0,x)$ 附近是微分同胚，所以 (6.3) 把第四章的辛化（令 $r=e^s$）直接认成接触型超曲面旁的一张局部坐标图。

## 6.2 单位余切球面为什么看见单位速度测地线

设 $Q$ 是黎曼流形，度量写作 $g$。在 $T^*Q$ 上取典范一形式 $\theta$、辛形式 $d\theta$，并以所选度量定义
$$
E(q,p)=\tfrac12 |p|_{g^{-1}}^2,\qquad
S^*Q=\{(q,p):E(q,p)=1/2\}.
\tag{6.4}
$$
在局部坐标里 $\theta=\sum_i p_i\,dq^i$。沿余切纤维的径向场 $Y=\sum_i p_i\partial_{p_i}$ 满足 $\iota_Y d\theta=\theta$，而 $dE(Y)=2E$。因此 $S^*Q$ 是正则水平集，$Y$ 横截它；由命题 6.1，$\theta|_{S^*Q}$ 的 Reeb 场就是 $V_E|_{S^*Q}$，并没有再乘一个沿轨道变化的因子。

**定理 6.2（测地流的余切提升）。** $S^*Q$ 上的 Reeb 轨道投影为单位速测地线；反过来，单位速测地线 $q(t)$ 以 $p(t)=g_{q(t)}(\dot q(t),\,\cdot\,)$ 提升为 Reeb 轨道。因此，周期 Reeb 轨道对应闭合且首尾速度一致的单位速测地线，其周期等于测地线长度。

**证明。** 在坐标中 $d\theta=\sum_i dp_i\wedge dq^i$。把 $V_E$ 收缩进去，与 $-dE$ 比较得到
$$
\dot q^i=\frac{\partial E}{\partial p_i}=g^{ij}p_j,\qquad
\dot p_i=-\frac{\partial E}{\partial q^i}
=-\tfrac12(\partial_i g^{jk})p_jp_k.
\tag{6.5}
$$
此处及以下对重复出现的同一坐标指标求和。记 $v^i=\dot q^i$，于是 $p_i=g_{ij}v^j$。对逆矩阵恒等式求导，有
$$
\partial_i(g^{-1})=-g^{-1}(\partial_i g)g^{-1},
$$
故 (6.5) 的第二条化为 $\dot p_i=\tfrac12(\partial_i g_{jk})v^j v^k$。对 $p_i=g_{ij}v^j$ 求时间导数并整理，得到
$$
g_{ij}\dot v^j+
\tfrac12(\partial_jg_{ik}+\partial_kg_{ij}-\partial_i g_{jk})v^jv^k=0.
$$
这正是把测地线坐标方程的上指标用 $g$ 降下来。每步都可逆，故给定测地线时，其度量对偶提升确实满足 (6.5)。在 $S^*Q$ 上 $g_{ij}v^iv^j=2E=1$；位置和余切坐标首尾都相同，恰好等价于位置和速度都相同。长度就是单位速度积分得到的时间。这里不假设 $Q$ 完备，结论沿轨道的定义区间成立。

**例题 6.3（平直圆周）。** 若 $Q=\mathbb R/\ell\mathbb Z$，弧长坐标为 $q$，则 $S^*Q$ 的两支是 $p=+1$ 和 $p=-1$。它们上面的形式分别是 $dq$ 与 $-dq$，所以 Reeb 流分别以速度 $+1$ 和 $-1$ 绕圈，每一支的最小正周期都是 $\ell$。若只观察底空间，两个方向经过的是同一条圆；在余切球面上它们是不同的轨道。

## 6.3 同一椭球面上，两个角速度可以不同步

在 $\mathbb C^2$ 中写 $z_j=x_j+i y_j$，$j=1,2$。取
$$
\lambda=\tfrac12\sum_{j=1}^2(x_j\,dy_j-y_j\,dx_j),\qquad
\omega=d\lambda=\sum_{j=1}^2 dx_j\wedge dy_j.
$$
给定 $a,b>0$，令 $\Sigma_{a,b}$ 是
$$
F(z_1,z_2)=\frac{|z_1|^2}{a}+\frac{|z_2|^2}{b}=1
\tag{6.6}
$$
的椭球面。这里 $a,b$ 是两个坐标圆的半径平方。对应的 Liouville 场为 $Y=\frac12\sum_j(x_j\partial_{x_j}+y_j\partial_{y_j})$，满足 $dF(Y)=F$。因此 $Y$ 横截 $\Sigma_{a,b}$，且在其上 $R_\alpha=V_F$。令 $a_1=a,\ a_2=b$，直接收缩验证
$$
V_F=2\sum_{j=1}^2 a_j^{-1}(x_j\partial_{y_j}-y_j\partial_{x_j}).
$$
故 Reeb 流为
$$
\phi_t(z_1,z_2)=\bigl(e^{2it/a}z_1,e^{2it/b}z_2\bigr).
\tag{6.7}
$$
这个写法即使某个 $z_j=0$ 也有效，不必给零向量选角度。

**命题 6.4（椭球面闭轨道）。** 在 $\Sigma_{a,b}$ 上，两条坐标轴圆是简单周期 Reeb 轨道，最小正周期分别为 $\pi a,\pi b$。若 $a/b$ 无理，它们是仅有的两条简单周期轨道。若 $a/b=m/n$，其中 $m,n$ 为互素正整数，写 $a=m\ell_0,\ b=n\ell_0$，则两坐标均非零的每点都位于周期轨道上，最小正周期为 $\pi mn\ell_0$。

**证明。** “简单”指按最小正周期只走一遍，不把一次绕行的整数次遍历算成新轨道。轴圆只需一个复相位回到 $1$，所以结论由 (6.7) 立即得到。两坐标都非零时，时间 $T>0$ 必须同时满足 $T/(\pi a),T/(\pi b)\in\mathbb Z$ 才能返回；若比值无理，不存在这样的 $T$。若 $a/b=m/n$，令 $T/(\pi\ell_0)$ 同时是 $m,n$ 的正整数倍；由互素性，最小值为 $mn$。在 $a=b$ 的球面上，流正好同时旋转两个坐标，因而轨道是复射影映射 $(z_1,z_2)\mapsto[z_1:z_2]$ 的纤维。

对一条周期为 $T$ 的 Reeb 轨道 $\gamma(t)$，作用量定义为 $\int_\gamma\alpha$，此处等于 $\int_0^T\alpha(R_\alpha)\,dt=T$。所以把一条轨道重复 $k$ 次，作用量也乘 $k$。另一个可见差异是横向微扰。第一轴圆上 $\xi=\ker\alpha|_{T\Sigma}$ 恰是第二坐标的复直线：切向条件固定了 $z_1$ 方向的实径向分量，$\alpha=0$ 再去掉它的角向分量。由 (6.7)，流在时间 $\pi a$ 对这条复直线的导数是乘 $e^{2\pi i a/b}$。第二轴圆上则对第一复直线乘 $e^{2\pi i b/a}$。这两个旋转就是沿周期轨道的接触平面上的线性返回映射。无理比值时，任意次遍历的返回映射都没有特征值 $1$；有理比值时，某个遍历会有特征值 $1$。于是“同样是椭球”并不意味着接触形式有相同的周期数据。

> 接触平面场与 Reeb 流应分开看。椭球面都通过从原点逐射线伸缩与标准球面微分同胚，拉回的 $\lambda$ 只是乘上一个正函数，故接触平面对应。改变了该正函数，Reeb 周期却可以从处处闭合变到仅剩两条简单闭轨道。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 设 $\rho:S^3\to(0,\infty)$ 光滑，定义 $j(u)=\rho(u)u$，令 $\Sigma=j(S^3)\subset\mathbb C^2$。用本章的标准 $\lambda$ 证明 $j$ 是嵌入、$\Sigma$ 接触型，且 $j^*(\lambda|_\Sigma)=\rho^2\lambda|_{S^3}$。判断 $j$ 何时严格保持这两个指定的一形式。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 在边长为 $\ell_x,\ell_y>0$ 的矩形平直环面上，取余切能量面 $|p|^2=\rho^2$，$\rho>0$。对互素整数对 $(m,n)\ne(0,0)$，求沿该绕行类型的全部可能余切方向和最小正 Reeb 周期。说明这与单位余切情形相比怎样缩放；区分有向绕行 $(m,n)$ 和 $(-m,-n)$。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 在 $\Sigma_{3,5}$ 上写出两条轴圆和两坐标均非零的轨道的最小正周期。一条混合轨道走完它的最小周期时，两个坐标各转了几圈？取 $T=5\pi$ 与 $T=30\pi$，分别给出 $\phi_T$ 的全部不动点。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 对 $a/b=m/n$ 为既约正有理数的椭球面，求第一、第二轴圆各自最早在哪一次正整数遍历上，接触平面里的线性返回映射有特征值 $1$。把这些遍历的作用量和混合轨道的最小作用量相比较。再说明比值无理时为什么无这样的遍历。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 令 $D_{a,b}$ 为 (6.6) 左端不超过 $1$ 的实四维椭球，令 $\Sigma_{a,b}$ 取它的外向边界定向。求 $\int_{\Sigma_{a,b}}\alpha\wedge d\alpha$，不用球面积公式：可以先按 $z_1$ 的极径对 $z_2$ 平面圆盘积分。把结果写成两个轴圆最小作用量的乘积。

</div>
