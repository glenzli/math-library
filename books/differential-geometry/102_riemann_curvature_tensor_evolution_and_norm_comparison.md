# 第一百零二章　完整 Riemann 曲率张量的演化与范数比较

第八十九章给出 Ricci 张量演化，但在四维及以上，Ricci 张量不能决定完整 Riemann 曲率。为了进一步从曲率范数界推导空间导数估计，须建立完整曲率张量的演化方程。本章通过时间变分与第二 Bianchi 恒等式，识别并抵消二阶导数项，将其余项表示为固定维数的曲率二次缩并。

## 102.1 协变曲率张量的时间变分

设 $g(t)$ 为 $n$ 维非空紧闭流形上给定的光滑 Ricci 流，记 $P=\operatorname{Ric}$，$R$ 为标量曲率，$T=\operatorname{Rm}$ 为全协变四阶曲率张量。采用与第十章一致的次序
$$
 T_{ijkl}=\langle R^M(e_i,e_j)e_k,e_l\rangle,\qquad
 P_{jk}=\sum_i T_{ijki}
$$
（缩并用当前正交标架）。所以常截面曲率 $\kappa$ 时 $T_{ijkl}=\kappa(\delta_{jk}\delta_{il}-\delta_{ik}\delta_{jl})$。记 $L=\partial_t-\Delta$，$\Delta$ 为每一时刻的粗 Laplace，时间导数作用在固定参数域的张量分量上。

第四十六章给联络时间变分 $C=\partial_t\Gamma$。由于 $g_t=-2P$，
$$
 C_{jkl}=g_{lm}C^m{}_{jk}
                  =-(\nabla_jP_{kl}+\nabla_kP_{jl}-\nabla_lP_{jk}).
 \tag{102.1}
$$
曲率作为 $(1,3)$ 张量的时间变化为 $\nabla_iC^m{}_{jk}-\nabla_jC^m{}_{ik}$：在坐标中对 $\partial_i\Gamma^m_{jk}-\partial_j\Gamma^m_{ik}+\Gamma\Gamma-\Gamma\Gamma$ 求时间导数，再将联络乘积项并入 $C$ 的两个协变导数，即得此式。降下一个指标还须计入度量变分。于是在任一点的法正交标架中，

时间微分必须在固定局部坐标分量上计算，再在所考察的单个时刻选择正交法标架表示结果；不沿随时间移动的正交标架另求张量分量导数，否则还会引入标架导数。
$$
 \partial_t T_{ijkl}
   =-2\sum_mP_{lm}T_{ijkm}
          +\nabla_i C_{jkl}-\nabla_j C_{ikl}.
$$
令
$$
 D_{ijkl}=\nabla_i\nabla_lP_{jk}-\nabla_i\nabla_kP_{jl}
                        -\nabla_j\nabla_lP_{ik}+\nabla_j\nabla_kP_{il}.
$$
由 (102.1) 可整理为
$$
 \partial_tT_{ijkl}
    =D_{ijkl}-[\nabla_i,\nabla_j]P_{kl}-2\sum_m P_{lm}T_{ijkm}.
 \tag{102.2}
$$
其中 $[\nabla_i,\nabla_j]P$ 表示曲率对协变二阶张量的交换作用，不再包含未知张量的最高阶导数。

例如 $([\nabla_i,\nabla_j]P)_{kl}=-\sum_m(T_{ijkm}P_{ml}+T_{ijlm}P_{km})$，由曲率对两个协变输入的作用得到。因此这一项确为 $\operatorname{Rm}$ 与 Ricci 的二次代数乘积。

## 102.2 第二 Bianchi 恒等式与曲率演化的二次反应

完整的第二 Bianchi 恒等式给
$$
 \nabla_aT_{ijkl}+\nabla_iT_{jakl}+\nabla_jT_{aikl}=0 .
$$
利用 $T_{ijkl}=-T_{jikl}=-T_{ijlk}=T_{klij}$，可推出缩并式
$$
 \nabla^a T_{ajkl}=\nabla_lP_{jk}-\nabla_kP_{jl}.
 \tag{102.3}
$$
具体地，将 $T_{ajkl}$ 改写为 $T_{klaj}$，对
$\nabla_aT_{klaj}+\nabla_k T_{laaj}+\nabla_lT_{akaj}=0$
缩并 $a$，第二、三项分别变为 $\nabla_kP_{lj}$、$-\nabla_lP_{kj}$，即得 (102.3)。

由第二 Bianchi 恒等式先取一次散度，得到
$$
 (\Delta T)_{ijkl}=\nabla^a\nabla_i T_{ajkl}
                           -\nabla^a\nabla_jT_{aikl}.
$$
把两个导数换序，再代入 (102.3)，得

在换序之后，两项的散度部分分别为 $\nabla_i(\nabla_l P_{jk}-\nabla_k P_{jl})$ 与 $-\nabla_j(\nabla_lP_{ik}-\nabla_kP_{il})$，恰先组成 (102.2) 中定义的 $D_{ijkl}$。这一步固定了交换项的符号。
$$
 (\Delta T)_{ijkl}=D_{ijkl}
     +\sum_a\big(([\nabla_a,\nabla_i]T)_{ajkl}
                         -([\nabla_a,\nabla_j]T)_{aikl}\big).
 \tag{102.4}
$$
这些交换作用由黎曼曲率本身给出。例如对任意协变 $k$ 阶张量 $A$，
$$
 ([\nabla_i,\nabla_j]A)(v_1,\ldots,v_k)
       =-\sum_{\alpha=1}^k A(v_1,\ldots,R^M(e_i,e_j)v_\alpha,\ldots,v_k)
$$
（在当前点的法正交标架中写作这样的分量公式）。所以 (102.2)、(102.4) 相减以后，二阶项 $D_{ijkl}$ 完全抵消。剩余项可以精确写为
$$
 \begin{aligned}
 (LT)_{ijkl}={}&-2\sum_mP_{lm}T_{ijkm}
                  -([\nabla_i,\nabla_j]P)_{kl}\\
          &-\sum_a([\nabla_a,\nabla_i]T)_{ajkl}
                    +\sum_a([\nabla_a,\nabla_j]T)_{aikl}.
 \end{aligned}
 \tag{102.5}
$$
由于 $P$ 本身是 $T$ 的一次缩并，右端各项均为两个完整曲率张量的固定缩并，不再含曲率的空间导数。

下文用 $Q_g(T,T)$ 表示 (102.5) 给出的那一组双线性缩并。它的下标提醒所用度量会随时间变化，但在每一时刻的正交标架中，缩并只由有限的指标求和与固定整数系数组成。由各个指标的 Cauchy–Schwarz 及固定维数上有限项范数相加，存在只依赖 $n$ 的有限常数 $C_n$ 使
$$
 \boxed{LT=Q_g(T,T),\qquad |Q_g(T,T)|\le C_n|T|^2 .}
 \tag{102.6}
$$
该二次结构由明确的协变导数交换式推出，并非仅由量纲推测；不需要每个缩并的锐常数。对 $Q_g$ 作空间协变微分时，由 $\nabla g=0$，缩并系数不产生额外的空间导数。

若希望明确一个非锐常数，可按练习102.3的逐分量估计：每个固定分量的两个含 $P$ 项各不超过 $2n^{3/2}|T|^2$，两个四阶张量交换缩并各不超过 $4n^2|T|^2$。总计不超过 $12n^2|T|^2$（$n\ge1$），再对 $n^4$ 个分量取平方和开方，可取 $C_n=12n^4$。

## 102.3 时变范数的演化估计

对任意协变 $k$ 阶张量 $A$，范数平方由 $k$ 个逆度量缩并。因 $\partial_tg^{-1}=2g^{-1}Pg^{-1}$，在固定时间正交标架中将 $P$ 对角化为 $\lambda_i$，逆度量导数给
$$
 \partial_t|A|^2
    =2\langle\partial_tA,A\rangle
           +2\sum_{i_1,\ldots,i_k}
                         (\lambda_{i_1}+\cdots+\lambda_{i_k})
                                       A_{i_1\ldots i_k}^2 .
$$
所以第二项的绝对值至多 $2k|P||A|^2$。另一方面，固定时刻的度量相容性给 $\Delta|A|^2=2\langle\Delta A,A\rangle+2|\nabla A|^2$。由此
$$
 L|A|^2\le2\langle LA,A\rangle
                            -2|\nabla A|^2+2k|P||A|^2.
 \tag{102.7}
$$
对 $T$ 取 $k=4$，并用 $|P|\le\sqrt n\,|T|$（对 Ricci 缩并的每一项用 Cauchy–Schwarz 再求和），(102.6) 给
$$
 \boxed{
 L|T|^2\le-2|\nabla T|^2+C_n'|T|^3 ,
 }
 \tag{102.8}
$$
其中 $C_n'$ 只依赖维数。范数由随时间演化的逆度量确定，不能按固定范数求时间导数。式 (102.7) 给出相应逆度量变分项的统一估计。

例如采用上述 $C_n=12n^4$，由 (102.7) 及 $|P|\le\sqrt n|T|$，可取 $C'_n=24n^4+8\sqrt n$。这一常数仅用于维数统一估计，不代表最佳的曲率反应系数。

## 102.4 完整曲率的短时标量比较

设 $|T(0)|\le K$，$K>0$，记 $S=|T|^2$ 和 $c=C_n'$，必要时增大 $c$ 使其正。从 (102.8) 得 $LS\le c S^{3/2}$。对标量常微分方程 $y'=c y^{3/2}$、$y(0)=K^2$，显解为
$$
 y(t)=\frac{K^2}{(1-cKt/2)^2}
                         \quad\left(0\le t<\frac{2}{cK}\right).
$$
在任意一个分母正且已有流光滑的紧时间段，$S$ 和 $y$ 都有有限上界，函数 $z\mapsto c z^{3/2}$ 在相应非负区间内 Lipschitz。因此 $w=S-y$ 满足 $Lw\le b(x,t)w$，其中 $b$ 为两值间的差商（相等时取导数），且有一致上界。以指数因子乘 $w$，用正最大值点反证即可得到
$$
 |T(t)|\le\frac{K}{1-cKt/2}
 \quad\text{在上述已有光滑时间段}.
 \tag{102.9}
$$
若 $K=0$，可取零比较解 $y=0$。在任意已有紧光滑时间段内 $S$ 有界，由 $L S\le c\sqrt S\,S$ 和零初值的最大值原理即得 $S=0$。上述估计是给定光滑解的曲率先验界，而非流的存在或延拓定理。

还可在任意已有时刻 $t_0$ 重新开始比较。若 $|T(t_0)|\le K$，则在 $t_0\le t<t_0+2/(cK)$ 的共同光滑区间得到分母 $1-cK(t-t_0)/2$ 的同一上界。$K=0$ 则由零初值保持平坦，并不需要再对 $K$ 除法。

下一章将利用 (102.6) 内部二次缩并结构对空间导数作交换，从而在完整曲率已有统一界时给出一阶和二阶曲率导数估计。

## 习题

<div data-mb-exercise="ch102-ex01">

**练习 102.1。** 在常截面曲率 $\kappa$ 的 $n$ 维度量上，直接计算 $|T|^2$、$|P|^2$ 和 $R$。用这些值核对 $|P|\le\sqrt n\,|T|$。

</div>

<div data-mb-exercise="ch102-ex02">

**练习 102.2。** 对协变三阶张量 $A$，若 $LA=0$ 在给定 Ricci 流上成立，推出 $L|A|^2$ 的上界；若另有 $|P|\le K$，导出 $\max|A(t)|$ 的指数估计。

</div>

<div data-mb-exercise="ch102-ex03">

**练习 102.3。** 用协变张量的固定时刻曲率交换公式，给 $\left|\sum_a([\nabla_a,\nabla_i]T)_{ajkl}\right|$ 一个只依赖 $n$ 的 $|T|^2$ 分量上界。说明怎样从分量上界得到 (102.6) 中所需的整体范数界。

</div>

<div data-mb-exercise="ch102-ex04">

**练习 102.4。** 假定在闭 Ricci 流的 $[0,t]$ 上有 $|T|\le K$，从 (102.8) 和 $\partial_t dV=-R dV$ 导出 $\int|T|^2dV$ 的指数上界与 $\int_0^t\int|\nabla T|^2dV\,ds$ 的积分上界。

</div>

<div data-mb-exercise="ch102-ex05">

**练习 102.5。** 核对 (102.9) 中常微分方程的显式解及最大值比较。令 $\widehat g(s)=Q g(s/Q)$，证明 (102.8) 和 (102.9) 在新尺度下保持相同形式。

</div>

[查看本章题解](SOLUTIONS.md#第一百零二章)
