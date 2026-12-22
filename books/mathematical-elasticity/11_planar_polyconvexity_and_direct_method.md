# 第十一章　能量不是凸的，为什么仍可能取得最小值

把两个形变的梯度逐点平均，得到的面积伸长率通常不是原来两个面积伸长率的平均。于是非线性弹性不宜把所有条件都硬塞进关于梯度的一个凸函数。不过面积伸长率也不是任意的：在二维它能写成一个散度，并且随有界的 Sobolev 形变保留特殊的弱连续性。本章用这两条线索证明一个有边界位移的存在定理，再用仿射边界给出一个无需解平衡方程的极小解。

## 11.1　在多一维的空间里取凸

**定义 11.1（平面多凸性）。** 若存在定义于 $\mathbb R^{2\times2}\times\mathbb R$ 的正常、凸、下半连续函数 $g$，使
$$
W(F)=g(F,\det F),
\tag{11.1}
$$
就称此处的 $W$ 有多凸表示。这里允许 $g$ 取 $+\infty$，但不取 $-\infty$，且至少在一点有限。二维的非平凡矩阵子式正是四个一阶分量加一个二阶行列式。凸性检查的是把这些量暂当独立坐标后的 $g$，不是复合函数 $W$。

**例 11.2（有限域不是凸集）。** 取 $p>2$ 及
$$
\psi(s)=
\begin{cases}s-1-\log s,&s>0,\\+\infty,&s\le0.\end{cases}
$$
它在正半轴上有 $\psi''(s)=s^{-2}>0$，往 $0$ 趋近时发散，因而是凸下半连续函数。故 $g(F,s)=|F|^p+\psi(s)$ 给出多凸表示。$W$ 在 $I$ 和 $-I$ 处都有限，因为在平面 $\det(-I)=1$；但在二者中点 $0$ 为无穷大，所以它不凸。

## 11.2　行列式为什么有弱极限

以下 $\Omega\subset\mathbb R^2$ 为有界 Lipschitz 域，$p>2$。弱收敛 $\varphi_j\rightharpoonup\varphi$ 在 $W^{1,p}(\Omega;\mathbb R^2)$ 中理解。

**定理 11.3（二维行列式的弱连续性）。** 在上述假设下，
$$
\det\nabla\varphi_j\rightharpoonup\det\nabla\varphi
\quad\text{于 }L^{p/2}(\Omega).
\tag{11.2}
$$

**证明。** 对平滑 $\varphi=(\varphi_1,\varphi_2)$ 用乘法法则及混合偏导交换，
$$
\det\nabla\varphi=
\partial_1(\varphi_1\partial_2\varphi_2)
-\partial_2(\varphi_1\partial_1\varphi_2).
\tag{11.3}
$$
局部用平滑函数强逼近 $W^{1,p}$ 时，每个乘积由 Hölder 不等式在 $L^{p/2}$ 中收敛，故式子对 Sobolev 形变也按分布成立。Rellich 紧嵌入给出 $\varphi_j\to\varphi$ 在 $L^p$ 中强收敛：若全列不强收敛，可从偏离极限的子列中再次取强收敛子列，其极限必为原弱极限，矛盾。于是式 (11.3) 的每个乘积对光滑紧支撑检验函数收敛，因为一个因子强收敛于 $L^p$，另一个因子弱收敛于 $L^p$，且域有界使 $L^p\subset L^{p/(p-1)}$。另一方面，$\|\det\nabla\varphi_j\|_{L^{p/2}}$ 一致有界。由于 $p/2>1$，该空间自反，任意弱聚点由分布极限唯一确定，于是得到全列的弱收敛。证毕。

注意式 (11.3) 并没有主张任意弱收敛矩阵场的行列式也弱收敛。交叉偏导抵消发生在矩阵行确实是梯度时；它也是这条论证使用形变场结构的地方。

## 11.3　用直接法把极小序列留在原问题里

**定理 11.4（平面多凸能量取到极小值）。** 设 $W$ 如 (11.1)，$g(F,s)\ge -C$ 对所有 $(F,s)$ 成立，且 $W(F)\ge c|F|^p-C$，其中 $c>0$、$p>2$。取 $\varphi_*\in W^{1,p}(\Omega;\mathbb R^2)$ 作为给定边界位移的一个延拓，并设仿射空间
$$
\mathcal A=\varphi_*+W_0^{1,p}(\Omega;\mathbb R^2)
$$
中至少有一个有限能量的竞争者。则 $\mathcal E(\varphi)=\int_\Omega W(\nabla\varphi)\,dx$ 在 $\mathcal A$ 中取得最小值。

**证明。** 取有限能量的极小序列。强制性给出 $\nabla\varphi_j$ 的 $L^p$ 界；对零迹差 $\varphi_j-\varphi_*$ 用 Poincaré 不等式，得到整个 $W^{1,p}$ 的界。自反性与闭仿射空间的弱闭性给出弱收敛子列及极限 $\varphi\in\mathcal A$。由定理 11.3，配对变量
$$
(\nabla\varphi_j,\det\nabla\varphi_j)
\rightharpoonup(\nabla\varphi,\det\nabla\varphi)
\quad\text{于 }L^p\times L^{p/2}.
$$
Mazur 引理给出这列配对变量的有限尾部凸组合，强收敛到右端。再取子列可逐点几乎处处收敛。凸性保证每个组合的 $g$ 积分不大于原尾部的能量上确界；该上确界趋于极小值。对 $g+C$ 用下半连续性和 Fatou 引理，得到 $\mathcal E(\varphi)\le\inf_{\mathcal A}\mathcal E$。由于 $\varphi\in\mathcal A$，等号成立。证毕。

这里平均的是成对变量，绝不是把平均梯度的行列式当作平均行列式。可令 $g$ 在 $s\le0$ 时无穷，从而有限能量的极小解满足 $\det\nabla\varphi>0$ 几乎处处；也可用闭凸指示函数限制 $s=1$。前者仍不能保证形变全局一一对应，后者在边界位移不合适时可行集甚至为空。定理只给极小解存在，不给一般唯一性或额外正则性。更一般的材料模型与高维子式可读 [Ball 的原论文](https://people.maths.ox.ac.uk/~ball/Papers/Ball77.pdf)。

## 11.4　仿射边界时，一次 Jensen 不等式可以做完

**命题 11.5（梯度和行列式的平均都由仿射边界固定）。** 若 $\varphi-F_0x\in W_0^{1,p}$，则
$$
\frac{1}{|\Omega|}\int_\Omega\nabla\varphi\,dx=F_0,\qquad
\frac{1}{|\Omega|}\int_\Omega\det\nabla\varphi\,dx=\det F_0.
\tag{11.4}
$$
在有下界的多凸能量下，若 $W(F_0)<\infty$，则 $\varphi(x)=F_0x$ 是极小解。

**证明。** 令 $v=\varphi-F_0x$，先取 $v$ 光滑且紧支撑。各偏导积分为零；$\det\nabla v$ 的积分由 (11.3) 同样为零。逐项展开二维行列式，
$$
\det(F_0+\nabla v)=\det F_0+\operatorname{cof}F_0:\nabla v+\det\nabla v.
$$
用光滑紧支撑函数在 $W^{1,p}_0$ 中强逼近，矩阵乘积在 $L^{p/2}$ 中收敛，故积分等式对任意这样的 $v$ 成立。对有限能量的竞争者，Jensen 不等式应用在 $(\nabla\varphi,\det\nabla\varphi)$ 上，得 $\frac{1}{|\Omega|}\int_\Omega W(\nabla\varphi)\,dx\ge g(F_0,\det F_0)=W(F_0)$。仿射形变取等，无穷能量竞争者不影响结论。证毕。

**例 11.6（仿射边界可能不容许保面积变形）。** 若 $F_0=2I$，第二个平均值必须为 $4$。于是不存在满足该边界且 $\det\nabla\varphi=1$ 几乎处处的形变。这不是能量选得不好，而是边界与约束不相容。

## 面积条件来自梯度结构，不来自凸性

多凸性的作用，是让积分能量在可控制的弱变量上仍然下半连续。二维行列式的散度表示负责把这些补充变量和极限梯度重新接上；仿射边界甚至把它们的平均完全锁定。不要把局部行列式约束误读为全局不穿插，也不要把有极小解误读为解唯一。

## 习题

<div data-mb-exercise="ch11-ex01">

**11.1** 证明 $|F|^4+\psi(\det F)$ 是正常的非凸多凸能量；检查使它不凸的两个端点及中点。

</div>

<div data-mb-exercise="ch11-ex02">

**11.2** 设 $\varphi_1=x+xy,\ \varphi_2=y+x^2$。逐项计算式 (11.3)，再直接计算 Jacobian 行列式作为检查。

</div>

<div data-mb-exercise="ch11-ex03">

**11.3** 设 $F_0=I+s e_1\otimes e_2$，边界为 $F_0x$，约束 $\det\nabla\varphi=1$。求 $\int_\Omega|\nabla\varphi|^4$ 的最小值，并证明极小解唯一。

</div>

<div data-mb-exercise="ch11-ex04">

**11.4** 在 $(0,1)\times(0,4\pi)$ 上构造光滑形变，满足 Jacobian 行列式处处为正，却不是一一对应。提示：固定半径，让极角绕行不止一圈。

</div>

<div data-mb-exercise="ch11-ex05">

**11.5** 比较两个仿射边界 $F_0=\operatorname{diag}(2,1)$ 与 $F_1=\operatorname{diag}(2,1/2)$：保面积约束下哪些可行？给出理由和一个可行形变。

</div>

[习题解答](SOLUTIONS.md#第十一章)
