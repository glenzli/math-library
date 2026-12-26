# 习题解答

## 第一章

[返回第一章习题](01_left_leibniz_identity_and_lie_quotient.md#习题)

<div data-mb-solution="answer-leib-01-two-dimensional" data-mb-for="leib-01-two-dimensional">

**1.1。** $\lambda_a(a)=0,\lambda_a(b)=b$，所以其矩阵为 $\operatorname{diag}(0,1)$。$\lambda_b=0$。任一平方为某个 $b$ 的倍数，而 $[a+b,a+b]=b$，所以 $I_L=kb$。$\lambda_{\alpha a+\beta b}=\alpha\lambda_a$，故 $Z_\ell(L)=kb$。商为由 $a+kb$ 生成的一维交换李代数。

</div>

<div data-mb-solution="answer-leib-01-opposite-convention" data-mb-for="leib-01-opposite-convention">

**1.2。** 反括号左端等于 $[z,[y,x]]$。两个右端依次等于 $[y,[z,x]]$ 和 $[[z,y],x]$，它们的和正是式 (1.1) 对 $z,y,x$ 的展开。又 $\{x,x\}=[x,x]$，故两种约定的平方空间相同。

</div>

<div data-mb-solution="answer-leib-01-products" data-mb-for="leib-01-products">

**1.3。** 逐坐标平方总落到 $I_L\times I_M$。取元素 $(x,0)$ 及 $(0,y)$，其平方分别为 $([x,x],0)$ 与 $(0,[y,y])$。这两类平方的线性组合张成 $I_L\times I_M$，故它就是直积的平方理想。将 $(x,y)$ 送到 $(x+I_L,y+I_M)$ 是满保括号映射，核为该理想，于是李商为 $L_{\mathrm{Lie}}\times M_{\mathrm{Lie}}$。

</div>

<div data-mb-solution="answer-leib-01-derivations" data-mb-for="leib-01-derivations">

**1.4。** $D([x,x])=[D(x),x]+[x,D(x)]$ 是两个交叉项之和。按定理 1.2 的极化式，它属于 $I_L$，由线性性知 $D$ 保持整个 $I_L$。对 $y\in L$，
$$
(D\lambda_x-\lambda_xD)(y)=D([x,y])-[x,D(y)]=[D(x),y],
$$
所以得到所述算子等式。在商上令 $\bar D(x+I_L)=D(x)+I_L$，其良定义性由 $D(I_L)\subseteq I_L$ 给出，原导子等式取商后仍成立，因此 $\bar D$ 为李代数导子。

</div>

<div data-mb-solution="answer-leib-01-characteristic-two" data-mb-for="leib-01-characteristic-two">

**1.5。** 每个括号都落在 $kb$ 中，而在任一位置有 $b$ 的括号都为零。因此式 (1.1) 的三个双重括号项都为零。原括号是对称的，特征为 $2$ 时这也满足 $[x,y]=-[y,x]$，但 $[a,a]=b\ne0$，不交错。平方理想是 $kb$，李商是一维且括号为零。

</div>

## 第二章

[返回第二章习题](02_modules_and_left_central_extensions.md#习题)

<div data-mb-solution="answer-leib-02-scalar-action" data-mb-for="leib-02-scalar-action">

**2.1。** 两输入写成 $(at,um)$ 与 $(bt,vm)$，括号是 $(0,a\lambda v m)$。若 $\lambda=0$，全括号为零，所以平方理想为零，李商是二维交换李代数。若 $\lambda\ne0$，$(t,m)$ 的平方为非零的 $(0,\lambda m)$，已张成全部第二坐标。平方理想为 $0\oplus M$，李商是由 $t$ 生成的一维交换李代数。

</div>

<div data-mb-solution="answer-leib-02-same-space-lie-quotient" data-mb-for="leib-02-same-space-lie-quotient">

**2.2。** 截面元素 $(t,0)$ 的平方为 $(0,m)$，已经张成投影核，而且全部平方的第一坐标都为零，故平方理想等于核。如果存在保括号的截面，$t$ 的像应形如 $(t,cm)$，其中 $c\in k$。因为作用为零，任何这样的提升的平方都是 $(0,m)\ne0$；而 $[t,t]=0$ 在 $\mathfrak g$ 中成立。保括号会要求平方为零，矛盾。

</div>

<div data-mb-solution="answer-leib-02-invertible-action" data-mb-for="leib-02-invertible-action">

**2.3。** 设 $m_0=f(t,t)$，取 $x=a t,y=b t,z=c t$，三个内李括号都为零。式 (2.4) 所余两项 $x\cdot f(y,z)$ 与 $y\cdot f(x,z)$ 都是 $abc Tm_0$，条件成立。取 $b(t)=-T^{-1}m_0$ 并线性延拓，式 (2.5) 给 $f'(t,t)=m_0+Tb(t)=0$，双线性使 $f'$ 恒为零。

</div>

<div data-mb-solution="answer-leib-02-change-check" data-mb-for="leib-02-change-check">

**2.4。** 将原模型的括号经映射送出，第一坐标为 $[x,y]$，第二坐标为 $x\cdot v+f(x,y)-b([x,y])$。先送入新模型再相括，第二坐标是
$$
x\cdot(v-b(y))+f'(x,y)
=x\cdot v+f(x,y)-b([x,y]).
$$
第一坐标也相同。选 $-b(y)$ 使新增的 $x\cdot b(y)$ 消去，同时结果中的 $-b([x,y])$ 符合对整个括号换坐标的要求。映射可逆，逆在第二坐标加 $b(x)$。

</div>

<div data-mb-solution="answer-leib-02-obstruction" data-mb-for="leib-02-obstruction">

**2.5。** $a,b$ 的作用算子可交换，故确实给出交换李代数的表示。在式 (2.4) 取 $(x,y,z)=(a,b,b)$。第一项为 $a\cdot f(b,b)=1$。所有含内李括号的项都为零，$b\cdot f(a,b)$ 也为零。于是等式要求 $1=0$，不成立。由定理 2.2 的必要性，给定的坐标括号不满足左 Leibniz 恒等式。

</div>
