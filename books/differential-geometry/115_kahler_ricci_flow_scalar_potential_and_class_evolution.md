# 第一百一十五章　Kähler–Ricci 流为何能用一个随时间变化的势函数描述

此前研究的 Ricci 流保留度量的整体微分结构，却未必显然保留流形上另外指定的复结构。若初始度量是 Kähler 的，情况更加刚性：Ricci 张量具有正确的复类型，流沿着闭基本形式演化，并且移动的 Kähler 类能够事先从初始 Ricci 形式计算。这里从前面已证的 Ricci 行列式公式出发，写出流的标量抛物等价式。为证明条件确实在普通 Ricci 流中保持，还要使用一个明确的标量非线性抛物存在性输入以及第109章的普通 Ricci 流唯一性。

## 115.1 基本形式演化与上同调类

仍采用实 Ricci 流的时间规范
$$
 \partial_t g=-2\operatorname{Ric}_g,\qquad g(0)=g_0.
 \tag{115.1}
$$
若 $g(t)$ 在固定复结构 $J$ 下为 Kähler，则 $\omega(t)(X,Y)=g(t)(JX,Y)$，因 $J$ 不随时间变化，
$$
 \partial_t\omega=-2\rho(t).
 \tag{115.2}
$$
反过来，固定 $J$ 的正定 Kähler 形式族若满足 (115.2)，其对应实度量族就满足 (115.1)，因为任取 $X,Y$，有 $g(X,Y)=\omega(X,JY)$，同样 $\operatorname{Ric}(X,Y)=\rho(X,JY)$。这里的因子二是实 Ricci 流的时间选择；不能直接用某些复几何教材中的 $\partial_t\omega=-\rho$ 混换时间常数。

由 (113.6)，$[\rho(t)]=[\rho_0]$。所以对任何光滑正定 Kähler 流，
$$
 \boxed{[\omega(t)]=[\omega_0]-2t[\rho_0].}
 \tag{115.3}
$$
可选参考光滑闭实 $(1,1)$ 形式族
$$
 \theta(t)=\omega_0-2t\rho_0.
 \tag{115.4}
$$
在闭流形上，$\omega_0$ 正定，因此对足够小的 $t\ge0$，$\theta(t)$ 仍然正定；但在较长时间上，某个具体代表 $\theta(t)$ 不必一直正定。这与该同调类是否能由另一正定代表实现，是不同的两个问题。

## 115.2 不依赖全局势表示定理的规范选取

设已有一支光滑 Kähler–Ricci 流。令 $h(t),h_0$ 为其 Hermitian 矩阵。由于 $\det h(t)/\det h_0$ 为全局正函数，定义随时间变化的全局实函数
$$
 \varphi(t,x)=2\int_0^t\log\frac{\det h(s,x)}{\det h_0(x)}\,ds .
 \tag{115.5}
$$
用 (113.6) 展开 (115.2)：
$$
 \partial_t\omega=-2\rho_0+
                       2i\partial\bar\partial\log\frac{\det h(t)}{\det h_0}.
$$
将其从初始时刻积分，直接得到
$$
 \omega(t)=\theta(t)+i\partial\bar\partial\varphi(t).
 \tag{115.6}
$$
这个时间积分构造了所需势，不需要额外假设任何给定同调类的代表都能全局写成参考势的形式。

若用 $h_\theta(t)$ 表示 (115.4) 的系数矩阵（无须假设它本身一直正定），则 (115.5)–(115.6) 表明势满足
$$
 \boxed{
 \begin{aligned}
 \partial_t\varphi&=2\log
   \frac{\det((h_\theta(t))_{i\bar j}+\partial_i\partial_{\bar j}\varphi)}
        {\det h_0},\\
 \varphi(0,x)&=0,\qquad h_\theta(t)+(\partial_i\partial_{\bar j}\varphi)>0 .
 \end{aligned}}
 \tag{115.7}
$$
反过来，若 (115.7) 有光滑、始终正定的解，则 (115.6) 是闭实正定 $(1,1)$ 形式。对 (115.6) 求时间导数并使用 (115.7) 与 (113.6)，即得 $\partial_t\omega=-2\rho_\omega$；相应的实度量正是普通 Ricci 流。因此，这是光滑正定范围内的双向等价，而不只是必要条件。

一般一个势可增加仅依时间的常数 $c(t)$ 而不改变瞬时度量，但这样会在 (115.7) 左端增加 $c'(t)$。式 (115.5) 给出确定的时间规范，(115.7) 配上零初值不允许任意时间常数漂移。

## 115.3 标量抛物性与普通 Ricci 流中的 Kähler 保持

在正定解附近记 $H=h_\theta+\partial\bar\partial\varphi$ 的系数矩阵。对 (115.7) 的右侧线性化，有
$$
 D_\varphi\left(2\log\frac{\det H}{\det h_0}\right)[v]
            =2\sum_{ij} H^{i\bar j}\partial_i\partial_{\bar j}v
            =\Delta_{g_\varphi}v ,
 \tag{115.8}
$$
其中复逆指标与第112章相同；最后的实 Laplace 算子等式来自 Kähler 混合连接为零。其二阶主部在每个实非零余切方向为正，正定度量若在闭空间与紧时间段内一致不退化，则为一致严格抛物方程。与 Ricci–DeTurck 的张量系统不同，(115.7) 是对未知函数二阶导数完全非线性的标量方程。

在此使用经典严格抛物标量方程短时初值定理的完全非线性版本：闭光滑流形上，方程 $u_t=F(t,x,u,Du,D^2u)$，若 $F$ 在光滑初值的二阶 jet 附近光滑，且其对 Hessian 变量的导数处处为正定主部，则存在足够短时间的光滑解，解仍留在该开可容许区域。初值及空间为光滑、无边界，不涉及非齐次边界相容条件。这一完全非线性存在性输入比第105章的拟线性系统命题形式更一般，本章不把它当作已经证明的命题。

这里 $F$ 即 (115.7) 右边；由 $\theta(0)=\omega_0$、$\varphi(0)=0$，初值矩阵严格正定，(115.8) 核对了初始主符号；紧性给初值 jet 附近统一正定余量。故针对同一初始 Kähler 度量可构造一支短时光滑 Kähler–Ricci 流。

第109章已证明闭流形上的普通 Ricci 流唯一性。若一支普通 Ricci 流从同一 Kähler 初值出发，则和上述势解所给的普通 Ricci 流在共同短时间内一致，因此它在这一段也是 Kähler。继续到任意光滑存在时刻：假如保持条件的时间段有一个仍在光滑存在区间内的最早右端点，平滑极限度量仍 Hermitian、正定且基本形式闭合；以此刻为新初值重复短时构造与唯一性，便可向后延长 Kähler 性，矛盾。于是整个普通 Ricci 流光滑存在期间，在初始的固定复结构下均保持 Kähler。这一步须用存在性与唯一性；仅检查某时刻 Ricci 张量是 Hermitian 的，并不能单独取代保持性的完整论证。

## 115.4 上同调给出必要的时间界，但不是一般延拓证明

称一个实二阶 de Rham 类为 Kähler 类，如果它含有某个 Kähler 形式。在 (115.3) 下，只要流仍光滑正定，$[\omega_0]-2t[\rho_0]$ 必为 Kähler 类。例如若初始度量 Kähler–Einstein，$\rho_0=\lambda\omega_0$，则
$$
 \omega(t)=(1-2\lambda t)\omega_0
 \tag{115.9}
$$
是一个精确解，只要倍数为正。理由是常数缩放不改 Ricci 形式，故 (115.2) 左右相等。在 $\lambda>0$ 时当 $t$ 达到 $1/(2\lambda)$，该类变成零类，而闭正复维流形上 Kähler 形式不可能恰当：若 $\omega=d\eta$，那么 $\int_M\omega^m=\int_M d(\eta\wedge\omega^{m-1})=0$，与正体积矛盾。故此例不能在该时刻保持光滑正定，并确实由 (115.9) 退化。

例如两份正维 Kähler–Einstein 空间的积，
$$
 \omega(t)=(1-2\lambda_1t)\pi_1^*\omega_1+
            (1-2\lambda_2t)\pi_2^*\omega_2
$$
在两倍数均正时满足流方程（使用练习113.2）。若 $\lambda_1>0\ge\lambda_2$，第一因子先在有限时间消失，而第二因子可能保持大小或扩张。类的线性运动直接看出这两个因子的不同命运。但对于任意 Kähler 初值，证明只要移动的同调类仍为 Kähler 类就不会发生更早的有限时奇性，需要全局非线性先验估计；式 (115.3) 只在此提供必要约束，不能当作反向充分结论。

## 习题

<div data-mb-exercise="ch115-ex01">

**练习 115.1。** 由 (113.6) 直接积分 (115.2)，核对 (115.5) 的规范与 (115.6)；再说明在这一特定规范中 $\varphi(0)$ 与时间初导数分别为何值。

</div>

<div data-mb-exercise="ch115-ex02">

**练习 115.2。** 如果两个光滑可容许势 $\varphi,\psi$ 都满足 (115.7)，通过正定矩阵连线和对数行列式求导将其差方程写成线性抛物方程。用闭流形上的最大值原理独立推出势的唯一性。

</div>

<div data-mb-exercise="ch115-ex03">

**练习 115.3。** 对 Kähler–Einstein 初值 $\rho_0=\lambda\omega_0$，在 $c(t)=1-2\lambda t>0$ 的区间，明确写出 (115.7) 的一个空间常值解 $\varphi(t)$，并核对其正定条件和 (115.9)。分别讨论 $\lambda=0$ 与 $\lambda\ne0$。

</div>

<div data-mb-exercise="ch115-ex04">

**练习 115.4。** 设两个闭正维 Kähler–Einstein 流形的 Einstein 常数为 $\lambda_1>0$、$\lambda_2\le0$。证明其积流的两因子缩放解满足 (115.2)，并通过在第一因子切片上限制与积分，说明当 $t\ge1/(2\lambda_1)$ 时移动的上同调类不可能是 Kähler 类。

</div>

<div data-mb-exercise="ch115-ex05">

**练习 115.5。** 对复维数 $m$ 的光滑 Kähler–Ricci 流，由 Hermitian 行列式求导证明 $\partial_t\log(\det h(t)/\det h_0)=-R(t)$（$R$ 是实标量曲率），从而用积分得到整体体积的演化式。用 (115.9) 检验所有常数因子。

</div>

[查看本章题解](SOLUTIONS.md#第一百一十五章)
