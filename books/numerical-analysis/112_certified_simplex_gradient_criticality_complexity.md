# 第一百一十二章 认证插值梯度下降、临界性半径与评价复杂度

上一章得到只使用函数值的局部仿射插值模型，并可在已知光滑度与数据误差预算时给出近似梯度的绝对误差界。本章进一步把绝对误差转换为相对梯度认证：只有当采样尺度与当前梯度大小匹配时才执行下降，否则继续缩小采样。这样无需实际梯度即可给出可靠终止条件和复杂度，且不必依赖一次函数值下降测量是否可信。

## 112.1 梯度证书与临界性逻辑

设 $f:\mathbb R^n\to\mathbb R$ 连续可微、下界 $f_*$ 有限，梯度全局 $L$-Lipschitz，已知 $L>0$ 的认证上界。假设在每个当前点 $x$，每个采样尺度 $\Delta>0$，用最多 $m$ 次函数值评价构造模型梯度 $g(x,\Delta)$，能保证
$$
\boxed{\|g(x,\Delta)-\nabla f(x)\|\le A\Delta}
$$
其中 $A>0$ 为已知常数，与点及尺度无关。第111章给出具体实现：用固定几何的一顶点或中心正单纯形，逐采样点请求绝对误差 $\eta\le\gamma\Delta^2$（$\gamma\ge0$），就可采用对应 $A$，且 $m=n+1$（若线性插值解存在数值误差，还应计入证书）。在本章，仅用这个已认证关系，不再依赖特定插值形式。

目标为 $\|\nabla f(x)\|\le\varepsilon$，$\varepsilon>0$。固定相对误差比例 $0<\theta<1$、缩小因子 $0<\rho<1$、初始采样尺度 $\Delta_0>0$。在当前点反复：
$$
\begin{array}{ll}
\text{终止：}&\|g\|+A\Delta\le\varepsilon;\\
\text{接受模型：}&A\Delta\le\theta\|g\|\quad\text{且未终止};\\
\text{缩小采样：}&\text{其余情形，保持当前点，令 }\Delta\gets\rho\Delta .
\end{array}
$$
第一条件由三角不等式直接保证真实梯度范数不超过 $\varepsilon$，不需另外计算梯度。只缩小采样而不移动当前点，是为了使绝对误差界最终可小到证实某个条件。

设
$$
\delta_*=\frac{\theta\varepsilon}{A(1+\theta)}.
$$
证明当 $\Delta\le\delta_*$ 时必至少满足前两个条件之一：如果终止条件不成立，则 $\|g\|>\varepsilon-A\Delta\ge\varepsilon/(1+\theta)$，因而 $A\Delta\le\theta\varepsilon/(1+\theta)<\theta\|g\|$，模型必被接受。这说明即使 $g$ 依赖随尺度而变的确定性求值误差，内循环缩小尺度也必有限结束。若 $\nabla f(x)=0$，证书还保证足够小的尺度一定使第一条件成立，而不是陷入永不满足相对误差条件的无限缩小。

## 112.2 已接受模型保证真实下降

若模型被接受而不终止，则
$$
\langle\nabla f(x),g\rangle=\|g\|^2+\langle \nabla f(x)-g,g\rangle
\ge(1-\theta)\|g\|^2.
$$
因此 $-g$ 是真实下降方向，且选择固定步长系数 $\alpha=(1-\theta)/L$，执行 $x^+=x-\alpha g$。Lipschitz 梯度的下降引理给
$$
\begin{aligned}
f(x^+)&\le f(x)-\alpha\langle\nabla f(x),g\rangle+(L\alpha^2/2)\|g\|^2\\
&\le f(x)-\frac{(1-\theta)^2}{2L}\|g\|^2 .
\end{aligned}
$$
因为尚未终止且 $A\Delta\le\theta\|g\|$，有 $\varepsilon<\|g\|+A\Delta\le(1+\theta)\|g\|$。所以每个接受步的真实下降严格大于
$$
\boxed{\frac{(1-\theta)^2}{2L(1+\theta)^2}\varepsilon^2.}
$$
这是一条由先验模型证书直接推导的真实下降，而非由两次带噪函数值作比较推断；尤其评估目标点的函数值不属于该认证步骤的必要动作。实践若还需监测目标值或检查额外约束，可以另行评价，但其正确性不由上述无约束梯度证书自动提供。

## 112.3 共享半径，避免每步重新缩小的代价

算法按上一节移动到 $x^+$ 后，可直接沿用上一采样尺度 $\Delta$，不必恢复到 $\Delta_0$。于是全部采样尺度单调不增，而且只有第1节的缩小动作才使它严格变化。

设 $F_0=f(x_0)-f_*$。由于每次接受步有统一实际下降，接受次数 $N_s$ 满足
$$
N_s\le \frac{2L(1+\theta)^2 F_0}{(1-\theta)^2\varepsilon^2}.
$$
每次缩小使尺度乘 $\rho$，且已经证明任何 $\Delta\le\delta_*$ 都不能再触发缩小，故整个算法的缩小次数（跨全部外迭代）不超过
$$
N_r\le\max\left(0,\left\lceil
\frac{\log(\Delta_0/\delta_*)}{\log(1/\rho)}
\right\rceil\right).
$$
此外每个已经测试的尺度都不小于 $\underline\Delta=\min(\Delta_0,\rho\delta_*)$，因每次缩小前旧尺度必大于 $\delta_*$。算法每次模型计算若不终止，则要么接受并移动，要么缩小；两个动作次数上界均有限，故必遇到终止。总模型计算次数不超过 $N_s+N_r+1$（最后一次给终止证书），因此
$$
\boxed{N_{\rm eval}\le m\left[
\frac{2L(1+\theta)^2F_0}{(1-\theta)^2\varepsilon^2}
+\max\left(0,\left\lceil\frac{\log(\Delta_0/\delta_*)}{\log(1/\rho)}\right\rceil\right)+1\right].}
$$
在其他参数固定下，$\varepsilon\downarrow0$ 时评价次数为 $O(m\varepsilon^{-2})$，缩小次数只对数增加。若采用 $m=n+1$ 的中心正单纯形，主要模型评价代价线性依赖维数（在固定 $L,F_0,\theta$ 的上界参数情形），而几何常数及 $A$ 仍进入缩小次数与每次求值所需精度。不能把这读成所有问题上实际维度代价完全线性，因为那些常数、求值成本与仿真规模可能依赖于 $n$。

如果每次外迭代重新恢复到较大初始半径，上述共用半径总缩小次数的论证就不能直接使用：最多每次外迭代需要对数次数，于是评价复杂度可能带额外的对数因子。是否需要增大尺度取决于算法的实际性能目标，在这里保留单调半径正是获得简明统一预算的选择。

## 112.4 可调求值精度的工作量与固定噪声的限制

对第111章的中心正单纯形，若请求每个采样点误差上界 $\eta=\gamma\Delta^2$，$\gamma>0$，可取 $A=\sqrt n(L/2+\gamma)$。假设一次函数值评价在请求误差 $\eta$ 时的实际代价至多 $K\eta^{-p}$（$p>0$），且该预算可由求值程序可靠达到，则已测试尺度的统一下界 $\underline\Delta$ 给每次代价
$$
K(\gamma\Delta^2)^{-p}\le K\gamma^{-p}\underline\Delta^{-2p}.
$$
总工作量因而不超过 $K\gamma^{-p}\underline\Delta^{-2p}N_{\rm eval}$。其他参数固定、$\varepsilon$ 趋零时 $\underline\Delta$ 正比于 $\varepsilon$，故为
$$
O(m\varepsilon^{-2-2p}).
$$
这一区分说明，评价次数与仿真代价并不是同一个复杂度概念。

如果求值只能提供固定绝对误差 $\eta>0$，中心正单纯形的梯度证书是 $\sqrt n(L\Delta/2+\eta/\Delta)$，不能随尺度趋零而变成 $A\Delta$ 的形式。其最小认证值为 $\sqrt{2nL\eta}$。因此本章的任意小 $\varepsilon$ 的认证终止保证不再由固定噪声推出；只有在目标精度与噪声相协调、或能自适应降低 $\eta$ 时才适用。第110章还给任何仅利用固定误差函数值记录的算法一个平方根阶信息下界，故此限制不是单一插值公式才有。

## 112.5 强凸情形的改进

若进一步 $f$ 为 $\mu$-强凸（$\mu>0$），存在唯一最小点 $x_*$。标准强凸下界
$$
f(y)\ge f(x)+\nabla f(x)^T(y-x)+\frac\mu2\|y-x\|^2
$$
对 $y$ 取下确界，得到 $f(x)-f(x_*)\le\|\nabla f(x)\|^2/(2\mu)$。接受模型时 $\|\nabla f(x)\|\le(1+\theta)\|g\|$。代入第2节真实下降，便有
$$
f(x^+)-f(x_*)\le
\left(1-\frac{\mu(1-\theta)^2}{L(1+\theta)^2}\right)(f(x)-f(x_*)).
$$
令 $q=1-\mu(1-\theta)^2/[L(1+\theta)^2]\in(0,1)$（在正维空间中强凸和光滑常数满足 $\mu\le L$）。每次接受步的函数值差至多乘 $q$，缩小采样不改变函数值。又 $f$ 的 $L$-光滑性对一步 $x-\nabla f(x)/L$ 的下降给 $\|\nabla f(x)\|^2\le2L(f(x)-f(x_*))$。于是接受步足够多至使真实函数差 $\le\varepsilon^2/(2L)$，可证明真实梯度已 $\le\varepsilon$。若希望保证模型终止测试也触发，须留出误差裕量。例如当函数差 $\le\varepsilon^2/(8L)$ 时真实梯度 $\le\varepsilon/2$。只需选择
$$
A\Delta\le \varepsilon/4
$$
就有 $\|g\|+A\Delta\le\|\nabla f(x)\|+2A\Delta\le\varepsilon$。所以真实梯度小并不自动等于当前粗尺度的证书已足够，应通过临界性缩小或进一步接受步取得认证。

一个直接的对数接受次数界来自每个非终止接受步的真实梯度下界：
$$
\|\nabla f(x)\|\ge(1-\theta)\|g\|>
\frac{1-\theta}{1+\theta}\varepsilon
$$
并用光滑上界 $\|\nabla f\|^2\le2L(f-f_*)$。若经过 $N$ 个接受步后函数差满足 $q^N F_0\le [(1-\theta)/(1+\theta)]^2\varepsilon^2/(2L)$，则下一次不可能再有非终止接受，只能在有限缩小后终止。故强凸情形的接受次数进一步为 $O(\log(1/\varepsilon))$，加上共享半径的对数缩小次数，总评价次数也为 $O(m\log(1/\varepsilon))$（固定参数下）。此引申使用强凸性，不能对一般非凸问题套用。

## 习题

<div data-mb-exercise="ch112-ex01">

证明临界性缩放规则的可靠终止证书以及尺度 $\Delta\le\delta_*$ 时内循环必结束。

</div>
<div data-mb-exercise="ch112-ex02">

证明接受模型的真实下降量及非终止接受步的统一目标值减量，不使用额外函数值评价。

</div>
<div data-mb-exercise="ch112-ex03">

证明共享半径算法的接受次数、全程缩小次数、测试尺度下界和总评价上界。

</div>
<div data-mb-exercise="ch112-ex04">

对中心正单纯形的自适应精度请求推导总工作量估计，并解释固定有界误差为何不能保证任意小的终止容差。

</div>
<div data-mb-exercise="ch112-ex05">

在强凸条件下证明函数差的几何收缩及对数评价次数，明确真实梯度值小与模型停止条件之间的区别。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十二章)
