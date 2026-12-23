# 第十四章　近心点的一阶进动，怎样从平均势读出

上一章算出一条 Kepler 椭圆在不同半径上停留多久。现在给反平方引力加一个任意光滑的小中心势。原来的椭圆参数仍可用来给当前状态编号，但参数本身会缓慢变化。为了计算一次径向往返的进动，不必预先证明轨道始终贴着同一条椭圆：只要在这一圈中控制参数的变化量，再把近心方向的变化率沿均匀角积分。

## 14.1 在一圈里跟踪的是哪组量

考虑平面单位约化质量的 Hamilton 量
$$
H_\varepsilon=H_0(\Lambda)+\varepsilon R(\Lambda,h,\ell),\qquad
H_0(\Lambda)=-\frac{\kappa^2}{2\Lambda^2},\qquad
R(\Lambda,h,\ell)=U_1\bigl(\rho(\Lambda,h,\ell)\bigr).
$$
$U_1$ 是光滑中心势修正，$\rho$ 用第十一章的 Kepler 参数式从当前相空间坐标重构。由中心对称 $R$ 不依赖 $g$，所以 $h$ 仍严格守恒。本章只在 $0<h<\Lambda$ 内部的一块紧作用量区域工作，并令 $U_1$ 在相应半径邻域光滑。这样偏心率不贴近零或一，所有下面的误差界可取一致；圆轨道没有指定近心线，不应直接在圆上使用此表达。

记 $n(\Lambda)=\kappa^2/\Lambda^3$。Hamilton 方程给
$$
\dot\ell=n(\Lambda)+\varepsilon R_\Lambda,\qquad
\dot\Lambda=-\varepsilon R_\ell,\qquad
\dot g=\varepsilon R_h,\qquad \dot h=0.
\tag{14.1}
$$
下标都表示对所列相空间变量偏导。例如 $R_h$ 固定的是 $\Lambda,\ell$，不是偏近点角 $\chi$。

**一圈的作用量控制。** 初始点取 $\ell=0$、$\Lambda=\Lambda_*$，并固定 $h$。对足够小的 $|\varepsilon|$，直到 $\ell$ 首次增加 $2\pi$ 的整条运动，$\Lambda-\Lambda_*=O(|\varepsilon|)$ 一致成立；一圈结束恰有 $\Lambda=\Lambda_*$。

**证明。** 选一条含 $\Lambda_*$ 的小闭区间，使固定 $h$ 时它仍位于作用量域内，并使 $H_0'(\Lambda)=n(\Lambda)$ 有严格正的下界。光滑性让 $\partial_\Lambda H_\varepsilon\ge n_{\min}/2$ 对所有 $\ell$ 一致成立。保存初始能量，固定任意 $\ell$ 后解
$$
H_\varepsilon(\Lambda,h,\ell)=H_\varepsilon(\Lambda_*,h,0).
$$
在 $\Lambda_*$ 的差只有 $\varepsilon[R(\Lambda_*,h,\ell)-R(\Lambda_*,h,0)]$，绝对值不超过常数乘 $|\varepsilon|$。严格单调性与介值定理给唯一解，且由中值定理有 $|\Lambda-\Lambda_*|\le C|\varepsilon|$；对足够小的参数，解始终留在所选区间内。固定能量的该图是周期的，并由隐函数定理光滑。实际 Hamilton 流保持能量，且 $\dot\ell$ 有正下界，因此在有限时间沿此图完成一圈；不能跳到另一个根。$\ell=2\pi$ 时方程与 $\ell=0$ 相同，唯一解就是 $\Lambda_*$。

在这些坐标里 $p_\rho$ 的符号由 $\sin\chi$ 决定，而 $\chi-e\sin\chi=\ell$ 对当前 $e$ 严格递增。故 $\ell$ 由零到 $\pi$ 是向外，$\pi$ 到 $2\pi$ 是向内，$\ell=2\pi$ 确为下一近心点；此时物理方向就是 $g$。这一判断不需要把有摄动的轨道当成固定椭圆。

## 14.2 把进动化成一个平均势偏导

定义
$$
\bar R(\Lambda,h)=\frac1{2\pi}\int_0^{2\pi}R(\Lambda,h,\ell)\,d\ell .
$$
这是把 $\Lambda,h$ 固定在无摄动参考椭圆上的时间平均，正可用第十三章的公式计算。

**定理 14.1（一次径向周期的一阶进动）。** 在上述条件下，下一近心点相对起点的方向增量（在其小角实值提升中）为
$$
\Delta g=\frac{2\pi\varepsilon}{n(\Lambda_*)}\,
             \partial_h\bar R(\Lambda_*,h)+O(\varepsilon^2).
\tag{14.2}
$$

**证明。** 由 (14.1) 得
$$
\frac{dg}{d\ell}=\frac{\varepsilon R_h(\Lambda(\ell),h,\ell)}
 {n(\Lambda(\ell))+\varepsilon R_\Lambda(\Lambda(\ell),h,\ell)}.
$$
一圈内 $\Lambda-\Lambda_*=O(|\varepsilon|)$，$R_h$ 的 $\Lambda$ 偏导和 $n'$ 有界，分母有严格正的下界。因此分子去掉公共因子 $\varepsilon$ 后可用 $R_h(\Lambda_*,h,\ell)$，分母可用 $n(\Lambda_*)$，两处合起来在比值中只带来 $O(\varepsilon^2)$ 的统一误差。在 $\ell$ 的同一个完整区间积分，并把 $h$ 偏导移入对光滑函数的积分，就得 (14.2)。

例如 $U_1(\rho)=c/\rho^3$，平均是 $\bar R=c\kappa^3/(\Lambda^3h^3)$。代入 $n(\Lambda)=\kappa^2/\Lambda^3$ 得
$$
\Delta g=-\frac{6\pi\varepsilon c\kappa}{h^4}+O(\varepsilon^2).
$$
公式的符号既来自势修正的符号，也来自平均对 $h$ 的偏导。它说明为什么不能把某一个半径代进修正势就读出进动；每个半径参与的时间比例都包含在平均里。

## 习题

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 取 $U_1(\rho)=\alpha/(2\rho^2)$。用 (14.2) 求一阶近心点进动，并与第八章的精确可解模型核对。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 取 $U_1(\rho)=-c/\rho$。用平均势求一阶进动，再说明为何这一模型实际没有任何阶的近心进动。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 取 $U_1(\rho)=c\rho$。借半径平均求 $\bar R$ 与一阶进动；求 $h$ 偏导时明确什么保持不变。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 不从近心点出发，固定初始相位 $\ell_0\ne0$。说明当相位增加 $2\pi$ 时为什么仍有 $\Lambda_{\rm end}=\Lambda_{\rm start}$，以及这是否意味着位置回到原点位。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 从能量等式推出一圈内 $\Lambda(\ell)$ 相对 $\Lambda_*$ 的一阶展开。再取 $U_1=c/\rho$，求 $\ell=\pi$ 时的这一阶改变量。

</div>

[本章习题解答](SOLUTIONS.md#第十四章)
