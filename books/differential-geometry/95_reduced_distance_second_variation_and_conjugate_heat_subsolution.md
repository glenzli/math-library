# 第九十五章　约化距离何以提供一个反向共轭热核的比较对象

上一章的端点一阶方程联系约化距离、标量曲率及极小路径的终端速度。本章利用作用量的第二变分控制约化距离的 Laplace 算子。通过适当的沿路径变分场，并结合动态联络与缩并 Bianchi 恒等式，可得到光滑域中的 Laplace 上界及共轭热次解关系。

## 95.1 二阶变分：时间联络也参与交换

继续用第九十四章的反向 Ricci 流 $g(s)$、作用量 $\mathcal L$ 与最小路径。以下在某个端点 $(q,\tau)$ 附近假设存在第 94.4 节所给的光滑最小路径域。记 $X=\dot\gamma$。

取沿路径的光滑新参数变分场 $Y$（旧参数下可在初端有适度奇异的导数），满足 $Y(0)=0$；终端可不为零。选择具体变分 $\gamma(s,a)=\exp_{\gamma(s)}^{g(s)}(aY(s))$，其中指数映射取当前时刻度量。因此每个固定 $s$ 的变分曲线在空间上为测地线，在 $a=0$ 有 $D_aY=0$（这里 $Y$ 表示变分速度在全变分面的延拓）。无挠性给 $D_a X=D_sY$。

两个协变微分的交换不能直接照搬静态联络。记 $\dot\Gamma$ 为 $g(s)$ 的 Levi-Civita 联络随时间的导数，这是张量，和第 46.1 节的联络变分同形。在固定坐标中展开 $D_aD_sV-D_sD_aV$，普通混合导数相消，空间联络组合成曲率，而 $D_sD_aV$ 还会微分显含 $s$ 的 Christoffel 系数，故
$$
 [D_a,D_s]V=R^M(Y,X)V-\dot\Gamma(Y,V).
 \tag{95.1}
$$
其中曲率号如第十章。取 $V=Y$，在 $a=0$ 因 $D_aY=0$ 沿路径恒成立，$D_sD_aY=0$，于是 $D_aD_sY=R^M(Y,X)Y-\dot\Gamma(Y,Y)$。

在固定坐标下，$D_sV=\partial_sV+\Gamma(s)(X,V)$、$D_aV=\partial_aV+\Gamma(s)(Y,V)$。在交换计算中，$D_sD_aV$ 的 $\partial_s\Gamma$ 是显含时间的偏导，空间位置导数则已计入曲率项，因此附加项的符号为负。

固定 $s$ 对第一变分的被积函数再求一次 $a$ 导数，并用 $D_aY=0$、$D_aX=D_sY$，得到
$$
 \begin{aligned}
 \delta^2\mathcal L(Y,Y)
  =\int_0^\tau\sqrt s\big[
      &\nabla^2R(Y,Y)+2|D_sY|^2\\
      &-2\langle R^M(Y,X)X,Y\rangle
               -2\langle\dot\Gamma(Y,Y),X\rangle\big]ds .
 \end{aligned}
 \tag{95.2}
$$
曲率项的负号由输出内积的反对称性产生。由于直接对原作用量求二阶变分，并选取在每个固定 $s$ 的空间度量下为测地线的变分，终端也沿当前度量的测地线变化，故公式中无需另加端点加速度项。若相应的 $L$ 在终点光滑，则这些变分路径提供上界，并于 $a=0$ 取等，故

求变分时可使用新时间参数 $r=\sqrt s$，原作用量的被积式 (94.3) 在任一固定光滑变分族上光滑，因此可在有限紧参数区间内对变分参数求导。随后换回 $s>0$ 的表达式，初端所有项按新参数积分解释，避免了在旧时间中对不有界速度直接作未经控制的极限。
$$
 \nabla_q^2L(Y(\tau),Y(\tau))\le\delta^2\mathcal L(Y,Y).
 \tag{95.3}
$$
该式只给出 Hessian 上界，不要求所选变分路径对 $a\ne0$ 也达到最小作用量。

## 95.2 选择能够同时补偿时间尺度和度量伸缩的变分场

在终点取 $g(\tau)$ 的正交单位基 $e_i$。令沿 $\gamma$ 的向量场 $Y_i$ 满足
$$
 D_sY_i=\frac{Y_i}{2s}-\operatorname{Ric}^\sharp Y_i,\qquad
 Y_i(\tau)=e_i .
 \tag{95.4}
$$
实际可先令 $Y_i=\sqrt{s/\tau}\,Z_i$，则 $D_sZ_i=-\operatorname{Ric}^\sharp Z_i$。在新参数 $r=\sqrt s$ 下，这个方程变为 $D_rZ_i=-2r\operatorname{Ric}^\sharp Z_i$，路径及系数都光滑，故 $Z_i$ 延伸到初端。由 $g_s=2\operatorname{Ric}$，
$$
 \frac{d}{ds}\langle Z_i,Z_j\rangle
    =-\operatorname{Ric}(Z_i,Z_j)-\operatorname{Ric}(Z_i,Z_j)
        +2\operatorname{Ric}(Z_i,Z_j)=0.
$$
所以每个正时刻 $\{Z_i\}$ 都是正交单位基，$Y_i(0)=0$，且 $\langle Y_i,Y_j\rangle=(s/\tau)\delta_{ij}$。这些场在新参数中光滑且对应允许的变分路径，(95.2) 的各项积分在初端可积：例如 $Y_i=O(\sqrt s)$、$D_sY_i=O(s^{-1/2})$，而 $X=O(s^{-1/2})$。

具体地，加权的动能二阶项为 $O(s^{-1/2})$，曲率项为 $\sqrt s\,O(|Y_i|^2|X|^2)=O(\sqrt s)$，Hessian 势能项为 $O(s^{3/2})$，联络时间项为 $\sqrt s\,O(|Y_i|^2|X|)=O(s)$，故全部可积。这里利用紧时空域上曲率及相关导数的有限界。

取 (95.2) 和 (95.3) 的迹。联络时间变分公式将 $\partial_sg=2\operatorname{Ric}$ 代入，得
$$
 \dot\Gamma^k{}_{ij}=g^{k\ell}
       (\nabla_i\operatorname{Ric}_{j\ell}
          +\nabla_j\operatorname{Ric}_{i\ell}
          -\nabla_\ell\operatorname{Ric}_{ij}).
$$
因此 $\sum_i\dot\Gamma(Z_i,Z_i)=2\operatorname{div}\operatorname{Ric}^\sharp-\nabla R=0$，即缩并 Bianchi 恒等式。虽然单独的 $\dot\Gamma(Y_i,Y_i)$ 一般可能非零，但其求迹后消失。其余各项缩并如下：

在 (95.5) 中，用 $\sqrt s$ 乘每个求迹结果，得到共同前因子 $s^{3/2}/\tau$；$n/(2s^2)$ 来自 $2|Y_i/(2s)|^2$ 的求和，而交叉项为 $-2R/s$。联络时间变分项因等权正交缩并完全抵消。
$$
 \begin{aligned}
 \sum_i\nabla^2R(Y_i,Y_i)&=(s/\tau)\Delta R,\\
 \sum_i 2|D_sY_i|^2
   &=(s/\tau)\left(\frac{n}{2s^2}-\frac{2R}{s}
                                  +2|\operatorname{Ric}|^2\right),\\
 \sum_i\langle R^M(Y_i,X)X,Y_i\rangle
   &=(s/\tau)\operatorname{Ric}(X,X).
 \end{aligned}
$$
故
$$
 \Delta_q L\le\frac1\tau\int_0^\tau s^{3/2}
  \left(\Delta R+2|\operatorname{Ric}|^2-2\operatorname{Ric}(X,X)
                     -\frac{2R}{s}+\frac{n}{2s^2}\right)ds.
 \tag{95.5}
$$

## 95.3 通过路径方程消去时空积分

标量曲率在反向 Ricci 流上满足 $\partial_s R=-\Delta R-2|\operatorname{Ric}|^2$，由 (86.2) 反转时间即得。沿着 $\gamma$ 的全导数则是
$$
 \frac{dR}{ds}=-\Delta R-2|\operatorname{Ric}|^2+\langle\nabla R,X\rangle .
$$
另一方面，时间变化中的速度长度以及 (94.6) 给
$$
 \begin{aligned}
 \frac d{ds}|X|^2&=2\langle D_sX,X\rangle+2\operatorname{Ric}(X,X)\\
     &=-\frac{|X|^2}{s}-2\operatorname{Ric}(X,X)+\langle\nabla R,X\rangle.
 \end{aligned}
$$
合并后，(95.5) 中的前三项可以换写为
$$
 \Delta R+2|\operatorname{Ric}|^2-2\operatorname{Ric}(X,X)
    =\frac d{ds}(|X|^2-R)+\frac{|X|^2}{s}.
$$
于是对 (95.5) 作一次分部积分，其中
$s^{3/2}(|X|^2-R)$ 在初端趋向零（因为旧参数 $|X|=O(s^{-1/2})$）。得到

分部积分后，$-(3/2)\sqrt s(|X|^2-R)$ 与 $\sqrt s|X|^2-2\sqrt sR$ 相加为 $-\tfrac12\sqrt s(|X|^2+R)$；维数项的积分为 $(1/\tau)\int_0^\tau(n/2)s^{-1/2}ds=n/\sqrt\tau$。这核对端点化简中的两个系数。
$$
 \begin{aligned}
 \Delta_q L
 &\le\sqrt\tau(|X(\tau)|^2-R(q,\tau))
     -\frac{1}{2\tau}\int_0^\tau\sqrt s(|X|^2+R)\,ds
                                 +\frac{n}{\sqrt\tau}\\
 &=\sqrt\tau(|X(\tau)|^2-R(q,\tau))-\frac{L}{2\tau}
                                 +\frac{n}{\sqrt\tau}.
 \end{aligned}
$$
此时路径积分恰为原作用量。除以 $2\sqrt\tau$，并应用 (94.8) 的端点梯度关系，得
$$
 \boxed{
 \Delta\ell\le\tfrac12(|\nabla\ell|^2-R)
                        -\frac{\ell}{2\tau}+\frac{n}{2\tau}.
 }
 \tag{95.6}
$$
把一阶时间方程 (94.8) 和二阶空间上界结合，得到
$$
 \boxed{
 \partial_\tau\ell-\Delta\ell+|\nabla\ell|^2-R+\frac{n}{2\tau}\ge0.
 }
 \tag{95.7}
$$
式 (95.7) 是关于光滑最小路径域的点态不等式，若 $\ell$ 不可微，上述端点计算不能在该点原样应用。

## 95.4 与反向共轭热方程的对接

定义
$$
 v(q,\tau)=(4\pi\tau)^{-n/2}e^{-\ell(q,\tau)} .
$$
在光滑域，链式求导给
$$
 \frac{(\partial_\tau-\Delta+R)v}{v}
     =-\frac n{2\tau}-\partial_\tau\ell+\Delta\ell-|\nabla\ell|^2+R\le0.
 \tag{95.8}
$$
即 $v$ 是反向共轭热方程的**次解**。第 46.3 节采用正向 Ricci 流时间 $t$，共轭方程写为 $\partial_tu=-\Delta u+Ru$；这里翻转时间，因此等号方程为 $\partial_\tau v=\Delta v-Rv$，与 (95.8) 的符号完全相容。注意这个比较对象的形式由最小作用量得到，而不是先求出真正的共轭热核。

这里 $v>0$，故将次解式除以 $v$ 不改变不等式方向。反向时间下 $\mathcal A=\partial_\tau-\Delta+R$ 的零阶项为 $+R$；即使 $R$ 取负，点态链式计算也不变，整体比较时则需要显式控制零阶项。

由于反向 Ricci 流的体积元满足 $\partial_\tau dV_g=R\,dV_g$，若 $\Omega\subset M$ 是固定的光滑有边界紧子域，并在一段正时间内处处位于上述光滑域，则
$$
 \frac d{d\tau}\int_\Omega v\,dV_g\le\int_\Omega\Delta v\,dV_g
                           =\int_{\partial\Omega}\partial_\nu v\,dA_g .
 \tag{95.9}
$$
有边界子域的积分估计保留边界通量；若可在整个无边界紧流形上合法积分，则该项消失。定义约化体积 $\widetilde V(\tau)=\int_M v\,dV_g$。一般闭流形上的最小路径可能竞争，且割集会造成 $\ell$ 非光滑。因此须进一步处理弱导数或适当的支撑函数，方可从 (95.8) 推出整体单调性。这里的结论限于光滑域的点态不等式与局部积分。

在固定平直 Euclidean 模型中，$\ell=|q-p|^2/(4\tau)$，(95.6) 两边均为 $n/(2\tau)$，(95.8) 取等，且全空间的 Gaussian 积分直接为一；这提供了没有割集障碍的参考模型。

## 习题

<div data-mb-exercise="ch95-ex01">

**练习 95.1。** 将任意反向光滑 Ricci 流的联络变分公式缩并，逐项证明 $\sum_i\dot\Gamma(Z_i,Z_i)=0$，并说明在 (95.2) 中该项何以只在求迹之后才必然为零。

</div>

<div data-mb-exercise="ch95-ex02">

**练习 95.2。** 由 (95.4) 直接对 $\langle Y_i,Y_j\rangle$ 求时间导数，核对其长度缩放及 (95.5) 中平方范数项的三个系数。为何 $\delta^2\mathcal L$ 中 $|D_sY_i|^2$ 的初端奇异性仍可积分？

</div>

<div data-mb-exercise="ch95-ex03">

**练习 95.3。** 对平直 Euclidean 模型 $\ell=|q-p|^2/(4\tau)$ 计算 $\partial_\tau\ell$、$\nabla\ell$、$\Delta\ell$，逐项验证 (95.6)、(95.7)、(95.8) 的等号并求 Gaussian 积分值。

</div>

<div data-mb-exercise="ch95-ex04">

**练习 95.4。** 在静止闭 Ricci 平坦流形上，对尚未到达基点割集的光滑距离域，利用 $\ell=d_g(p,\cdot)^2/(4\tau)$ 和 (95.6) 推出 $ \Delta(d_g(p,\cdot)^2)\le2n$。说明为何这里无需假定截面曲率到处为零。

</div>

<div data-mb-exercise="ch95-ex05">

**练习 95.5。** 取固定光滑紧子域 $\Omega$，在其光滑最小路径时间区间内，若满足 $\partial_\nu v\le0$ 于全部边界点，证明约化体积在该子域上的积分不增加。为什么不能仅凭对这类子域的推导，就宣布整个流形的约化体积单调？

</div>

[查看本章题解](SOLUTIONS.md#第九十五章)
