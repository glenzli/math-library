# 第六十六章　有限辛 Heisenberg 群与 Stone–von Neumann 定理

本章将第四十五章的有限 Heisenberg 群推广至任意偶数维辛向量空间。利用非退化交错双线性型定义中心扩张，在一组辛坐标下构造有限域上的函数空间表示。通过有限群特征标正交性与不可约表示次数平方和定理，证明固定非平凡中心特征标时不可约表示的唯一性，并给出张量积分解。

## 66.1 辛向量空间与中心扩张

设 $F=\mathbb F_q$ 为奇特征有限域，$W$ 为一个 $2m$ 维 $F$-向量空间（$m\ge1$），带有非退化交错双线性型 $\omega:W\times W\to F$。交错性指 $\omega(v,v)=0$ 对任意 $v$ 成立，因而 $\omega(v,w)=-\omega(w,v)$；非退化性指对每个 $v\ne0$，存在 $w$ 使 $\omega(v,w)\ne0$。

定义 $H(W)=W\times F$ 上的乘法
$$
 (v,z)(w,t)=\left(v+w,z+t+\frac12\omega(v,w)\right).
 \tag{66.1}
$$
式中 $1/2$ 为域元素，其存在源于特征不为二。结合律可以直接展开：
$$
 \omega(v,w)+\omega(v+w,u)
 =\omega(w,u)+\omega(v,w+u),
$$
两边由双线性同为 $\omega(v,w)+\omega(v,u)+\omega(w,u)$，故 (66.1) 满足结合律。由双线性知 $\omega(v,0)=\omega(0,v)=0$，单位元为 $(0,0)$；由 $\omega(v,v)=0$ 代入 (66.1) 可验证逆元为 $(-v,-z)$。所以 (66.1) 定义一个群，其阶为 $q^{2m+1}$。

交换子按 $[g,h]=ghg^{-1}h^{-1}$ 约定计算为
$$
 [(v,z),(w,t)]=(0,\omega(v,w)).
 \tag{66.2}
$$
若 $(v,z)$ 与所有 $(w,t)$ 对易，则 $\omega(v,w)=0$ 对所有 $w$，由非退化性得 $v=0$。因此
$$
 Z(H(W))=\{(0,z):z\in F\}.
$$
固定任一非零 $v$，线性形式 $w\mapsto\omega(v,w)$ 非零，故作为到 $F$ 的线性映射为满射。由式 (66.2)，每个 $(0,z)$ 均可表示为一个交换子。故交换子群就是中心，阿贝尔化自然同构于 $W$ 的加法群。

群乘法采用辛形式的对称坐标表达，与第四十五章的上三角坐标表达形式不同，在奇特征中二者可通过中心坐标变换转换。该构造也使辛线性变换的作用直接可见：若 $S:W\to W$ 可逆且 $\omega(Sv,Sw)=\omega(v,w)$，则 $(v,z)\mapsto(Sv,z)$ 保持乘法（代入 (66.1) 即得），并以 $(v,z)\mapsto(S^{-1}v,z)$ 为逆映射，故为固定中心的群自同构。

## 66.2 标准辛坐标与 Weyl 函数空间模型

非退化交错型存在辛基。证明：取非零 $e$，由非退化性选取 $f$ 并缩放使 $\omega(e,f)=1$。令 $P=\operatorname{span}_F\{e,f\}$，则 $\omega|_P$ 非退化。对任意 $v\in W$，取 $p=\omega(v,f)e-\omega(v,e)f$，则 $\omega(v-p,e)=\omega(v-p,f)=0$。故 $W=P+P^\perp$，由 $\omega|_P$ 非退化知 $P\cap P^\perp=\{0\}$。若 $w\in P^\perp$ 与 $P^\perp$ 中全部向量均正交，则它亦与 $P$ 正交，故与 $W$ 全部正交，由非退化性得 $w=0$。因此 $P^\perp$ 上的限制非退化；对维数归纳，得到 $m$ 对辛基向量。于是可选坐标
$$
 W=F^m\oplus F^m,\qquad
 \omega((x,y),(x',y'))=x\cdot y'-y\cdot x'.
$$
其中点积是标准坐标双线性型。此时 (66.1) 可写为
$$
 (x,y,z)(x',y',z')
 =(x+x',y+y',z+z'+(x\cdot y'-y\cdot x')/2).
$$
当 $m=1,q=p$ 时，设第四十五章的中心坐标为 $z_{\mathrm{old}}$。令 $z_{\mathrm{old}}=z+xy/2$，则将 (66.1) 的对称乘法所得元素转换后，其新中心坐标为 $z+z'+(xy'-yx')/2+(x+x')(y+y')/2=(z+xy/2)+(z'+x'y'/2)+xy'$，恰为旧坐标中心分量之和，再加交叉项 $xy'$。该坐标变换双射，逆变换由中心坐标减去 $xy/2$ 得到，故与[早前矩阵 Heisenberg 群](45_finite_heisenberg_characters_and_central_tensor_rules.md)同构。

选定 $F$ 的任意非平凡加法字符 $\psi:F\to\mathbb C^\times$。在 $\mathcal V=\mathbb C^{F^m}$ 上，采用归一化内积
$$
 \langle f,g\rangle=q^{-m}\sum_{t\in F^m}f(t)\overline{g(t)} .
$$
定义平移与相位乘法算子
$$
 (T_x f)(t)=f(t+x),\qquad (M_y f)(t)=\psi(y\cdot t)f(t).
$$
二者均为酉算子：平移置换点指标函数基，而加法字符在有限加法群上的值为单位模复数，故相位乘法也保持内积。它们满足
$$
 T_xM_y=\psi(x\cdot y)M_yT_x.
 \tag{66.3}
$$
因为 $T_xM_y f(t)=\psi(y\cdot(t+x))f(t+x)$，即为右端作用。定义
$$
 \boxed{\rho_\psi(x,y,z)=
          \psi(z+x\cdot y/2)\,M_yT_x .}
 \tag{66.4}
$$

**命题。** 式 (66.4) 给出 $H(W)$ 在 $\mathcal V$ 上的酉表示，中心 $(0,0,z)$ 的作用为标量 $\psi(z)$。

**证明。** 酉性与中心公式直接由定义得出。对两个元素的乘积，根据 (66.3)，
$$
 \begin{aligned}
 &\rho_\psi(x,y,z)\rho_\psi(x',y',z')\\
 &=\psi(z+z'+x\cdot y/2+x'\cdot y'/2+x\cdot y')
                M_{y+y'}T_{x+x'} .
 \end{aligned}
$$
另一方面，将群乘法代入 (66.4) 后，标量因子中的字符参数为
$$
 z+z'+\frac{x\cdot y'-y\cdot x'}2
          +\frac{(x+x')\cdot(y+y')}2
 =z+z'+\frac{x\cdot y}2+\frac{x'\cdot y'}2+x\cdot y'.
$$
两式相同，故该映射定义群表示。证毕。

## 66.3 特征标与有限 Stone–von Neumann 唯一性

首先计算 $\rho_\psi$ 的特征标。当 $x\ne0$ 时，平移在点指标函数基上无固定指标，故迹为零；若 $x=0$，表示矩阵为对角矩阵，迹为
$$
 \psi(z)\sum_{t\in F^m}\psi(y\cdot t).
$$
若 $y=0$，求和为 $q^m$；若 $y\ne0$，映射 $t\mapsto y\cdot t$ 是到 $F$ 的非零线性形式，故满射且每个纤维大小为 $q^{m-1}$。另一方面，取 $z_0\in F$ 使 $\psi(z_0)\ne1$，将 $\sum_{u\in F}\psi(u)$ 中的求和变量平移 $z_0$，可见所得和值等于原和值乘 $\psi(z_0)$，故原和值为零。由此
$$
 \boxed{\chi_\psi(v,z)=
 \begin{cases}
 q^m\psi(z),&v=0,\\
 0,&v\ne0.
 \end{cases}}
 \tag{66.5}
$$

**定理（有限 Stone–von Neumann 唯一性）。** 对 $F$ 的每个非平凡加法字符 $\psi$，$H(W)$ 恰有一个等价类的不可约复表示，其中心作用为 $\psi$；它就是 (66.4)，维数为 $q^m$。

**证明。** 由 (66.5)，特征标在标准内积下的平方范数为
$$
 \langle\chi_\psi,\chi_\psi\rangle_{H(W)}
 =\frac{q\cdot(q^m)^2}{q^{2m+1}}=1.
$$
有限群复表示完全可约，表示的特征标范数平方等于各不可约分量重数的平方和。因此 $\rho_\psi$ 不可约。不同的 $\psi$ 对应的中心作用不同，故这些表示两两不等价。

下面证明列表完备。所有一维表示均在交换子群（恰为中心）上取一，故对应阿贝尔化 $W$ 的全部加法字符，共有 $q^{2m}$ 个。中心 $F$ 的加法群恰有 $q$ 个字符，其中非平凡者共有 $q-1$ 个，对每一个非平凡中心字符已构造一个维数 $q^m$ 的不可约表示。已经构造的互不等价不可约表示的次数平方和为
$$
 q^{2m}\cdot1^2+(q-1)(q^m)^2
 =q^{2m+1}=|H(W)|.
$$
由有限群不可约表示次数平方和定理，上述列表包含全部不可约表示等价类。特别地，每个非平凡中心字符下恰有一个不可约表示等价类。证毕。

因此固定非平凡加法字符后，表示的等价类与所选辛坐标无关：更换辛基重新使用 (66.4)，仍得到中心作用为同一个 $\psi$ 的不可约表示，因唯一性必等价。但唯一性仅保证存在同构，并不直接提供不同基变换所对应同构的标量归一化。

## 66.4 张量积分解与中心作用

对于两个非平凡中心字符 $\psi,\varphi$，由 (66.5) 可见
$$
 \chi_{\rho_\psi\otimes\rho_\varphi}(v,z)=
 \begin{cases}
 q^{2m}(\psi\varphi)(z),&v=0,\\
 0,&v\ne0.
 \end{cases}
$$
若 $\psi\varphi$ 非平凡，式 (66.5) 和张量积特征标公式说明整个张量积的特征标等于 $q^m\chi_{\psi\varphi}$。由复表示的特征标决定其同构类，得到 $\rho_\psi\otimes\rho_\varphi\simeq\rho_{\psi\varphi}^{\oplus q^m}$。若 $\psi\varphi=1$，张量积中心作用平凡并下降至阿贝尔化 $W$，其不可约成分均为一维字符。对 $v=0$，全部 $q^{2m}$ 个字符之和为 $q^{2m}$；对 $v\ne0$，由有限阿贝尔群的字符分离性，取满足 $\chi_0(v)\ne1$ 的字符 $\chi_0$，将所有字符乘以 $\chi_0$ 得到字符集的置换，故字符值之和为零。这与张量积特征标完全一致，因而每个一维字符恰出现一次。

直接推论：若有限维复表示 $V$ 对中心的作用为给定非平凡字符 $\psi$ 的标量作用，则 $V\simeq\rho_\psi^{\oplus r}$，其中 $r$ 为非负整数。事实上，完全可约性给出不可约直和分解，每个分量仍具有相同中心作用，故由唯一性定理都与 $\rho_\psi$ 等价。于是 $\dim_{\mathbb C}V=r q^m$，若 $V\ne0$ 则 $r\ge1$。该结论区分了非零表示与允许零表示的情形。

## 习题

<div data-mb-exercise="ch66-ex01">

直接用式 (66.1) 计算逆元和交换子，并利用非退化性证明中心只含 $v=0$ 的元素。

</div>

<div data-mb-exercise="ch66-ex02">

取 $q=3,m=2$，求群的阶、中心的阶、一维不可约表示数，以及非平凡中心对应不可约表示的个数和维数，验证次数平方和恒等式。

</div>

<div data-mb-exercise="ch66-ex03">

在标准辛坐标中验证公式 (66.4) 对两个元素相乘时的标量因子，并说明为何 $1/2$ 系数不能直接用于特征二。

</div>

<div data-mb-exercise="ch66-ex04">

设 $q=5,m=2$，取 $\psi(z)=e^{2\pi iz/5}$、$\varphi(z)=e^{4\pi iz/5}$。分解 $\rho_\psi\otimes\rho_\varphi$，并另行分解 $\rho_\psi\otimes\rho_{\overline\psi}$。

</div>

<div data-mb-exercise="ch66-ex05">

设某个非零有限维复表示对中心的作用为同一个非平凡字符的标量。证明维数只能是 $q^m$ 的正整数倍，并说明若维数恰为 $q^m$ 时该表示为什么不可约。

</div>
