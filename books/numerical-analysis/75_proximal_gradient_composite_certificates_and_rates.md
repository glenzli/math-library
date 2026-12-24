# 第七十五章　复合凸优化的近端梯度、残差与收敛率

前两章的投影梯度适用于光滑目标加一个闭凸可行集。更一般地，目标函数可含绝对值、稀疏正则项或其他不可微凸项；这些项未必只是集合的指示函数，但仍能通过一次特定的强凸子问题处理。本章把欧氏投影推广为近端映射，建立复合目标的一步比较不等式，并由它证明普通近端梯度的次线性率及强凸情形的全局残差证书。

## 75.1 近端映射的存在与最优条件

设 $h:\mathbb R^n\to(-\infty,+\infty]$ 为正常（proper）、下半连续凸函数。这里正常表示不取 $-\infty$ 且在至少一点有限。记 $\operatorname{dom}h=\{x:h(x)<\infty\}$。对 $\tau>0$ 定义

$$
\operatorname{prox}_{\tau h}(z)
=\mathop{\arg\min}_{v\in\mathbb R^n}\left\{h(v)+\frac{\|v-z\|^2}{2\tau}\right\}.
$$

它存在且唯一。证明先注意 $h$ 有全局仿射下界：取 $v_0\in\operatorname{dom}h$，图上方闭凸集 $\operatorname{epi}h$ 与点 $(v_0,h(v_0)-1)$ 可严格分离。分离泛函可取在图上方集有有限下界，故其最后系数非负（因图上方可沿最后坐标向上无限延伸），又因 $(v_0,h(v_0))$ 已在集内而下方一点严格分离，最后系数严格为正。除以此系数便得仿射下界。这使近端子问题的目标沿无穷远趋无穷，与下半连续性保证最小值存在。平方项严格凸，故唯一。

定义凸次梯度集合

$$
\partial h(v)=\{a:h(w)\ge h(v)+\langle a,w-v\rangle\quad\forall w\},
\quad v\in\operatorname{dom}h.
$$

若 $p=\operatorname{prox}_{\tau h}(z)$，利用与 $p+t(w-p)$ 比较最小值、用 $h$ 的凸性估计后除以 $t>0$、令 $t\downarrow0$，可得

$$
h(w)\ge h(p)+\left\langle\frac{z-p}{\tau},w-p\right\rangle.
$$

反过来，若上式对每个 $w$ 成立，加上平方距离展开即证明 $p$ 最小化子问题（且与最小值差至少 $\|w-p\|^2/(2\tau)$）。因此

$$
p=\operatorname{prox}_{\tau h}(z)
\quad\Longleftrightarrow\quad
(z-p)/\tau\in\partial h(p).
$$

从次梯度定义直接相加两个不等式可知其单调性：$a\in\partial h(p),b\in\partial h(q)$ 蕴含 $\langle a-b,p-q\rangle\ge0$。代入两个近端点有

$$
\langle z-w,p-q\rangle\ge\|p-q\|^2.
$$

故近端映射是一种坚定非扩张映射，特别 $\|p-q\|\le\|z-w\|$。

## 75.2 复合目标与基本一步不等式

设光滑函数 $f:\mathbb R^n\to\mathbb R$ 凸、可微且梯度 $L$-Lipschitz，其中 $L>0$。例如 $C^2$ 函数满足 $0\preceq\nabla^2 f\preceq LI$ 即满足这些条件。复合目标记为 $F=f+h$，假设它有一个最小点 $x_*$。设

$$
T_\tau(y)=\operatorname{prox}_{\tau h}(y-\tau\nabla f(y)),\qquad p=T_\tau(y).
$$

对任意 $v\in\operatorname{dom}h$，梯度 Lipschitz 性与凸性分别给

$$
f(p)\le f(y)+\langle\nabla f(y),p-y\rangle+\frac L2\|p-y\|^2,
\qquad f(v)\ge f(y)+\langle\nabla f(y),v-y\rangle .
$$

近端最优性给 $(y-p)/\tau-\nabla f(y)\in\partial h(p)$，故

$$
h(p)-h(v)\le\left\langle\frac{y-p}{\tau}-\nabla f(y),p-v\right\rangle.
$$

相加抵消梯度项，并用平方距离展开，得到关键估计

$$
\boxed{
F(p)-F(v)\le
\frac{\|y-v\|^2-\|p-v\|^2}{2\tau}
-\left(\frac1{2\tau}-\frac L2\right)\|p-y\|^2 .}
$$

当 $0<\tau\le1/L$，最后项非正。注意 $y$ 可以不属于 $\operatorname{dom}h$，因为证明不使用 $h(y)$；只要求 $p$ 和比较点 $v$ 在定义域内。这个事实是下一章加速迭代的必要条件之一。

## 75.3 普通近端梯度的次线性率

设 $0<\tau\le1/L$，从 $x_0\in\operatorname{dom}h$ 递归 $x_{k+1}=T_\tau(x_k)$。由一步不等式以 $v=x_k$ 比较，

$$
F(x_{k+1})-F(x_k)\le
-\left(\frac1\tau-\frac L2\right)\|x_{k+1}-x_k\|^2.
$$

所以目标值非增。再以 $v=x_*$ 比较并舍去非正项，

$$
2\tau(F(x_{k+1})-F(x_*))
\le\|x_k-x_*\|^2-\|x_{k+1}-x_*\|^2.
$$

对 $k=0,\ldots,N-1$ 求和，右侧望远镜不超过 $\|x_0-x_*\|^2$。因每个目标差非负且非增，总和至少为 $N[F(x_N)-F(x_*)]$，故

$$
F(x_N)-F(x_*)\le\frac{\|x_0-x_*\|^2}{2\tau N}.
$$

不需要强凸条件即可得到 $O(N^{-1})$ 的目标差上界。

## 75.4 强凸情形的残差

若光滑部分进一步满足 $mI\preceq\nabla^2 f\preceq LI$ 全局成立（$m>0$），则 $F=f+h$ 因强凸性及 $h$ 的仿射下界而有唯一最小点。它满足 $-\nabla f(x_*)\in\partial h(x_*)$：必要性用沿 $x_*+t(v-x_*)$ 的凸值上界比较最小值并令 $t\downarrow0$，充分性由次梯度条件及 $f$ 的凸性。由近端最优条件，它等价于 $x_*=T_\tau(x_*)$。

如第73章，未近端的梯度点映射具有收缩界 $q_\tau=\max(|1-\tau m|,|1-\tau L|)$，近端非扩张使 $T_\tau$ 保持同一界。对任何 $0<\tau<2/L$，定义 $R_\tau(y)=(y-T_\tau y)/\tau$，则

$$
\|y-x_*\|\le\frac{\tau}{1-q_\tau}\|R_\tau(y)\|.
$$

令 $p=T_\tau y$，则 $a_p=(y-p)/\tau-\nabla f(y)\in\partial h(p)$。因此

$$
r_p=\nabla f(p)+a_p
=(\tau^{-1}I-H_{yp})(y-p),
$$

其中 $H_{yp}$ 为线段 Hessian 平均。故 $\|r_p\|\le q_\tau\|R_\tau(y)\|$。由 $f$ 的强凸性与 $h$ 的次梯度不等式，$F(v)\ge F(p)+\langle r_p,v-p\rangle+(m/2)\|v-p\|^2$。完成平方、取 $v=x_*$ 得

$$
0\le F(p)-F(x_*)\le
\frac{q_\tau^2}{2m}\|R_\tau(y)\|^2.
$$

这同时提供了距离和更新点目标误差的后验证书。若 $h$ 是闭凸集的扩展值指标（集内零，集外 $+\infty$），近端映射即欧氏投影，完全恢复第73章的相应结论。

## 75.5 习题

<div data-mb-exercise="ch75-ex01">

证明正常下半连续凸函数具有仿射下界，近端子问题存在唯一最小点，并推导其特征次梯度条件。

</div>

<div data-mb-exercise="ch75-ex02">

从次梯度单调性证明近端映射坚定非扩张。若 $h(v)=\lambda|v|$ 定义在实线上且 $\lambda>0$，计算其近端映射（软阈值公式）。

</div>

<div data-mb-exercise="ch75-ex03">

证明复合目标的一步比较不等式，说明为何即使梯度点 $y$ 不在 $h$ 的定义域内仍适用。

</div>

<div data-mb-exercise="ch75-ex04">

推导普通近端梯度的目标下降量和 $O(N^{-1})$ 上界；在光滑部分强凸时推导收缩残差及更新点误差证书。

</div>

<div data-mb-exercise="ch75-ex05">

设 $F(x)=\tfrac12(x-3)^2+|x|$，从 $x_0=-1$ 出发，取 $\tau=1/2$。算出前两次近端梯度更新和最优点，验证第二次更新的后验目标误差界。

</div>

[本章习题解答](SOLUTIONS.md#第七十五章)
