# 第一百零二章　完整曲率张量的演化中，哪部分真正是热方程的主部

第八十九章推导的是 Ricci 张量的演化；在四维及以上，它无法确定完整的 Riemann 曲率。上一章的曲率爆破选择却直接控制了完整曲率范数。要进一步追踪各阶空间导数，先要取得完整曲率张量的演化关系。这里必须保留足够精确的二阶导数，并将剩余项明确识别为维数固定的曲率二次缩并。

## 102.1 曲率张量及度量变分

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
其中 $[\nabla_i,\nabla_j]P$ 是协变二阶张量的曲率交换作用，不是剩余的最高阶未知导数。

## 102.2 空间 Laplace 恰含有相同的二阶项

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
因此每一项都是两个完整曲率张量的固定缩并（因为 $P$ 自身是 $T$ 的一次缩并），没有曲率的一阶或二阶空间导数留在右端。

下文用 $Q_g(T,T)$ 表示 (102.5) 给出的那一组双线性缩并。它的下标提醒所用度量会随时间变化，但在每一时刻的正交标架中，缩并只由有限的指标求和与固定整数系数组成。由各个指标的 Cauchy–Schwarz 及固定维数上有限项范数相加，存在只依赖 $n$ 的有限常数 $C_n$ 使
$$
 \boxed{LT=Q_g(T,T),\qquad |Q_g(T,T)|\le C_n|T|^2 .}
 \tag{102.6}
$$
不必求每一个缩并的最佳常数，但这里的二次性是从明确的交换式获得，而不是只靠量纲猜测。后续需要对 $Q_g$ 求空间协变导数时，$\nabla g=0$ 保证这些缩并的系数在协变意义下没有额外的空间导数。

## 102.3 曲率范数的估计要计入逆度量变化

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
其中 $C_n'$ 只依赖维数。若误把随时间变化的范数视作固定范数，逆度量变分项就会被漏掉；(102.7) 正是控制这个遗漏的统一方式。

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
若 $K=0$，同样比较可取零解 $y=0$，在已有紧光滑时间段上 $S$ 有界，$L S\le c\sqrt S\,S$，从零初值推出 $S=0$。这个估计提供的是已有光滑解的曲率先验上界，不能从它直接推论流必然存在直到某个正因子消失之前；存在和延拓还需要相应的拟线性抛物论证。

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
