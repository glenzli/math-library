# 第一百四十章　全纯张量的 Bochner 恒等式

曲率不仅用于控制高次上同调，也能直接限制全纯张量。这种限制来自一个特别简单的计算：对全纯截面的平方范数取复 Laplace 算子，结果是其协变导数的平方减去纤维曲率的迹。当底空间为 Kähler 流形时，切丛曲率的迹由 Ricci 张量决定，因此只知道 Ricci 的符号也可能得到全局消失或平行性的结论。

## 140.1　局部截面范数的微分

设 $(X,g)$ 为 Hermitian 复流形，$(E,h)$ 为 Hermitian 全纯向量丛，$D$ 为 Chern 联络，$s$ 为全纯截面。沿用第 122 章的曲率系数记号 $F_E=\sum R^E_{i\bar j}dz_i\wedge d\bar z_j$；对于局部线丛度量 $e^{-\phi}$，有 $R_{i\bar j}=\phi_{i\bar j}$。定义函数的复 Laplace 算子
$$
                      Lu=\sum_{i,j}g^{i\bar j}
                                       \partial_{z_i}\partial_{\bar z_j}u ,
$$
其中上指标表示 Hermitian 迹的收缩，局部取酉基时就是对角和。这个记号的符号使局部极大点处 $Lu\le0$，与正 Hodge Laplace 算子采用相反的符号规范。

在给定点先取局部全纯丛框架使 $h=I,\ \partial h=0$ 于该点；共轭给 $\bar\partial h=0$。由于全纯框架变化的一阶系数可任意指定，可由原框架乘一阶全纯矩阵并在小邻域保持可逆来实现此正规化。在此点 Chern 联络一阶系数为零，且二阶曲率系数为 $-\partial_i\partial_{\bar j}h$（将度量矩阵按列截面 $s$ 的范数 $s^*hs$ 书写）。于是直接对全纯系数列求导
$$
            \partial_i\partial_{\bar j}|s|_h^2
                     =\langle D'_i s,D'_j s\rangle
                                    -\langle R^E_{i\bar j}s,s\rangle .
\tag{140.1}
$$
这里内积对第一变量线性；按 $s^*hs$ 表示内积使右端的导数项正好从全纯列和其共轭列的分别求导产生。由于每一点可作上述正规化，等式是全局的 $(1,1)$ 型张量恒等式。取 Hermitian 迹得
$$
                      L|s|^2=|D's|^2-\langle\mathcal R_Es,s\rangle,
                \qquad\mathcal R_E=\operatorname{tr}_g R^E .
\tag{140.2}
$$
这就是本章使用的 Bochner 恒等式；它只要求 $s$ 全纯，不能对任意光滑截面忽略其 $D''$ 导数项。

## 140.2　由积分得到平行性和消失

现在设 $X$ 紧连通 Kähler，取体积为 $\omega^n/n!$，其中本章用 Wedge 规范 $\omega=i g_{i\bar j}dz_i\wedge d\bar z_j$。对光滑函数 $u$，
$$
                   Lu\,\frac{\omega^n}{n!}
                        =i\partial\bar\partial u\wedge
                                        \frac{\omega^{n-1}}{(n-1)!}.
$$
该恒等式在一点酉基下由楔积线性代数得到。因 $d\omega=0$，右端是恰当顶次形式，Stokes 定理给 $\int_X Lu\,\omega^n/n!=0$。将 (140.2) 积分：
$$
                 \int_X |D's|^2\,dV
                           =\int_X\langle\mathcal R_Es,s\rangle\,dV .
\tag{140.3}
$$
若 $\mathcal R_E$ 半负定，右端非正且左端非负，故两端均为零；光滑性令 $D's=0$，再由 $s$ 全纯有 $D''s=0$，所以 $Ds=0$。若进一步 $\mathcal R_E$ 在某点负定（不要求处处严格负），积分中的非正函数必须处处为零，故 $s$ 在此点为零。由于 $s$ 已平行且 $X$ 连通，它处处为零。

这里所需的是 $\mathcal R_E$ 的半负性，而不必假设向量丛曲率在每一个底方向都为负；这是比逐方向 Griffiths 半负性更弱的条件。对于 $\mathcal R_E=0$，也得到所有全纯截面为平行截面；反向平行截面必全纯。

## 140.3　切丛曲率的迹与 Ricci 曲率

Kähler 情形下切丛的 Chern 联络是 Levi-Civita 联络在 $T^{1,0}$ 上的限制。采用曲率四指标 $R_{i\bar j k\bar l}=\langle R^{T^{1,0}}_{i\bar j}\partial_{z_k},\partial_{z_l}\rangle$。Kähler 曲率的对称性
$$
               R_{i\bar j k\bar l}=R_{k\bar j i\bar l}
                                  =R_{i\bar l k\bar j}
$$
可在 Kähler 正规坐标中看出：一阶度量导数为零，曲率为度量的二阶负导数，而度量局部来自势的混合二阶导数，故交换同型指标不改变四阶导数。于是切丛曲率在底方向的迹为
$$
                   \langle\mathcal R_{T^{1,0}}\partial_{z_k},
                               \partial_{z_l}\rangle
                    =\sum_{i,j}g^{i\bar j}R_{k\bar l i\bar j}
                    =\operatorname{Ric}_{k\bar l}.
\tag{140.4}
$$
这里 Ricci 系数正是未除 $2\pi$ 的实 Ricci 形式 $-i\partial\bar\partial\log\det g$ 的 Hermitian 系数，因为切丛行列式曲率为 $\operatorname{tr}F_T$；归一化第一陈形式需再除 $2\pi$。切丛的曲率迹因此是 Ricci 张量抬起一个指标所得 Hermitian 自同态。

对偶丛的曲率是负转置，所以 $\mathcal R_{T^{1,0*}}$ 为相应的负转置 Ricci 自同态。张量积联络满足乘积法则：曲率作用是每一个因子曲率之和在各自槽位上作用。因此若 Ricci 自同态有实特征值 $\lambda_1,\ldots,\lambda_n$，在 $p$ 次全纯余切外幂 $\Lambda^p T^{1,0*}$ 的对应外积基方向，曲率迹特征值就是
$$
                              -(\lambda_{i_1}+\cdots+\lambda_{i_p}),
                                   \qquad i_1<\cdots<i_p .
\tag{140.5}
$$
同理在普通协变 $p$ 张量上是指标可重复的相应和。

## 140.4　三个基本推论

若紧连通 Kähler 流形的 Ricci 张量处处半正，且至少在一点正定，则 $(140.5)$ 对任意 $p\ge1$ 处处半负、在该点负定；第 140.2 节给所有正次数全纯协变张量（包括全纯 $p$ 形式）为零。若 Ricci 张量处处半负且在一点负定，则对全纯切丛直接应用 (140.4)，得到没有非零全纯向量场。两结论用到的是所选 Kähler 度量的 Ricci 符号，而不是仅仅抽象陈类的符号。

若 Ricci 曲率恒为零，则对任意有限次数的切、余切混合张量丛，曲率迹都是零。因此紧流形上的任意这类全纯张量均平行。特别地，$\Omega_X^p$ 的全纯截面，作为全纯余切外幂的截面，都是平行的；反过来任意平行 $p$ 形式若是 $(p,0)$ 型，则必为全纯形式。一个平行张量由其在任意一点的值唯一决定，在该点允许的值正是 holonomy 群在相应张量空间上的不变向量：若某个值被所有闭路平行传输固定，则沿任意路径传输到任意点与路径选择无关，得到全局平行张量。故 Ricci 平坦条件把全纯张量空间化为 holonomy 表示论问题。下一章将把这一观点应用于典范线丛及具体商流形。

## 习题

<div data-mb-exercise="ch140-ex01">

**练习 140.1。** 给平凡 Hermitian 全纯线丛的度量 $h=e^{-|z|^2}$，取全纯截面 $s(z)=1$。在 $z=0$ 直接计算范数的复 Laplace 值及 (140.2) 的两项并核对符号。

</div>

<div data-mb-exercise="ch140-ex02">

**练习 140.2。** 设紧连通 Kähler 流形上 $\mathcal R_E\le0$，且某一点 $\mathcal R_E<0$。写出从 (140.3) 推出 $H^0(X,E)=0$ 的每一步，并说明为什么不必假设所有点严格负。

</div>

<div data-mb-exercise="ch140-ex03">

**练习 140.3。** 在复维 $3$ 的一点取 Ricci 自同态特征值 $(1,2,4)$。分别求 $T^*$ 的第二外幂与第三外幂的曲率迹特征值。

</div>

<div data-mb-exercise="ch140-ex04">

**练习 140.4。** 若 $X$ 为紧 Ricci 平坦 Kähler 流形，切丛的全纯端同态 $A:T^{1,0}\to T^{1,0}$ 为什么是平行的？证明其特征多项式与点无关。

</div>

<div data-mb-exercise="ch140-ex05">

**练习 140.5。** 对紧 Ricci 平坦 Kähler 流形，证明任一非零全纯一形式处处非零，且其范数为常数；说明这如何约束其 holonomy 表示。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十章)
