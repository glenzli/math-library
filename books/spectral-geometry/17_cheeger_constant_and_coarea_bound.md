# 第十七章　一条细腰怎样限制最低振动频率

把一个闭曲面想成两块较大的区域用细颈连起来。在一边取近似常数，另一边取反号常数，只有经过细颈时才需要迅速变化。低频本征函数可能就有这种样子。但细颈的截面积要与哪一侧的体积比较？而且一个函数不只给一条截线，它的每个水平值都给一条不同的分割。本章把这些截线逐层积分，将一个关于边界面积的几何比例变成第一谱隙的平方下界。

## 17.1 用较小一侧的体积计量切口

设 $M$ 为闭连通 $d$ 维黎曼流形（$d\ge1$），$V=\operatorname{vol}(M)$。对带光滑边界的开子区域 $\Omega$，$A(\partial\Omega)$ 表示其 $(d-1)$ 维面积；在一维就是边界点的个数。定义
$$
h(M)=\inf_{\substack{\Omega\text{ 的边界光滑}\\
                     0<\operatorname{vol}(\Omega)\le V/2}}
           \frac{A(\partial\Omega)}{\operatorname{vol}(\Omega)} .
\tag{17.1}
$$
允许区域有多个分支。这个 Cheeger 常数用不超过半个流形的一侧作分母，等价于在任意非平凡光滑分割中总除以较小侧。定义取下确界，并不要求有某个光滑切口实现它。

对于实函数 $u$ 的一个中位数 $m$，有 $\operatorname{vol}\{u>m\}\le V/2$ 且 $\operatorname{vol}\{u<m\}\le V/2$。这样的 $m$ 可由分布函数的半体积位置得到，即取满足 $\operatorname{vol}\{u\le m\}\ge V/2$ 的最小阈值；分布函数的右连续及阈值由下逼近分别给出两个不等式。中位数与平均数用途不同：中位数保证两侧体积，平均数是 Laplace 谱里用于去除常数模态的正交坐标。

## 17.2 余面积公式把所有截面相加

对光滑 $u$ 与 $g=(u-m)_+$ 或 $g=(m-u)_+$，余面积公式及层层积分给
$$
\int_M |\nabla g|\,dV_g=\int_0^\infty A(\partial\{g>t\})\,dt,\qquad
\int_M g\,dV_g=\int_0^\infty \operatorname{vol}\{g>t\}\,dt .
\tag{17.2}
$$
第一式在 $g>0$ 的区域使用光滑函数的标量余面积公式；$g=0$ 处弱梯度为零。具体地，在正则点可取 $g$ 为一个局部坐标，体积元是面积元乘 $dt/|\nabla g|$；用分割统一后，临界点在左侧因梯度零不贡献，而临界值由 Sard 定理构成零测集。对几乎处处的正阈值，水平边界光滑。第二式是将 $g(x)=\int_0^\infty\mathbf1_{\{g(x)>t\}}dt$ 后交换非负积分。这也是下文将 $g$ 换作 $g^2$ 时所用的口径。

**命题 17.1（中位数的 $L^1$ 等周不等式）。** 对任意实光滑 $u$ 和它的中位数 $m$，
$$
 h(M)\int_M |u-m|\,dV_g\le \int_M|\nabla u|\,dV_g . \tag{17.3}
$$
作为对所有这类 $u,m$ 成立的统一系数，$h(M)$ 是最大的。

**证明。** 取 $g=(u-m)_+$。它的每个正超水平集体积不超过 $V/2$，从（17.1）有 $A(\partial\{g>t\})\ge h(M)\operatorname{vol}\{g>t\}$ 对几乎所有 $t>0$ 成立。按（17.2）积分得 $\int|\nabla g|\ge h(M)\int g$；对负部也相同。两部分的梯度积分和不超过 $\int|\nabla u|$，两函数和等于 $|u-m|$，得（17.3）。

反过来取（17.1）允许的任意 $\Omega$。在光滑边界的内侧小管领中记内向距离为 $r$，用非降光滑函数 $\psi(r/\delta)$ 在 $0<r<\delta$ 从零过渡到一，外部为零、深处为一，准备用作 $u_\delta$。取 $\psi$ 在两个接头平滑持平，使 $u_\delta$ 光滑。因为它在不小于半体积的外部为零，零是中位数。$u_\delta\to\mathbf1_\Omega$ 按 $L^1$ 收敛。又在管领中 $|\nabla r|=1$，面积元沿法向坐标为 $J(y,r)dA(y)$，且 $J(y,r)\to1$ 一致，于是
$$
\int_M|\nabla u_\delta|\,dV_g
 =\int_{\partial\Omega}\int_0^1 \psi'(s)J(y,\delta s)\,ds\,dA(y)
 \longrightarrow A(\partial\Omega).
$$
这里 $\int_0^1\psi'=1$。若（17.3）能用更大统一系数，它也要小于等于每个 $\Omega$ 的面积体积比，故不会超过 $h(M)$。

## 17.3 从 $L^1$ 的切口到 $L^2$ 的谱隙

**定理 17.2（Cheeger 下界）。** 若 $\lambda_1$ 是第十一章约定的闭连通流形 $-\Delta$ 的第一正特征值，则
$$
\lambda_1\ge h(M)^2/4 . \tag{17.4}
$$

**证明。** 给定实光滑的 $u$ 和中位数 $m$，分别令 $g=(u-m)_+$ 和 $g=(m-u)_+$。对各 $g^2$ 的正超水平集使用（17.1）和（17.2），得到
$$
h(M)\int_M g^2\,dV_g\le\int_M|\nabla(g^2)|\,dV_g
 \le 2\|g\|_2\|\nabla g\|_2.
$$
其中最后一步用了 $|\nabla(g^2)|=2g|\nabla g|$ 和 Cauchy–Schwarz。分别平方并约去 $\|g\|_2^2$（若为零相应结论平凡），再相加，得到
$\int |\nabla u|^2\ge (h(M)^2/4)\int (u-m)^2$。
若 $\int_M u\,dV_g=0$，则 $\int(u-m)^2=\int u^2+Vm^2\ge\int u^2$。对平均为零的非零 $u$ 取 Rayleigh 商下确界，即为（17.4）。复函数的 Rayleigh 商也由实虚部各自的同一不等式控制。

**例题 17.3（圆周可看见实际差距）。** 长度 $L$ 的圆周上，任何非平凡光滑区域至少有两个边界点，半圆弧恰有两点，故 $h=4/L$。第一正特征值是 $(2\pi/L)^2$，而（17.4）给 $4/L^2$。下界提供尺度与几何控制，却不等于给出准确频率。原始下界可参阅 [Cheeger 的论文](https://doi.org/10.1515/9781400869312-013)。本章未使用曲率条件；反过来从切口得到谱上界，将在下一章明确加入 Ricci 下界。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**17.1** 将度量换成 $\tilde g=c^2g$，$c>0$。由面积及体积的缩放写出 $\tilde h$，并核对 Cheeger 界两侧是否同阶缩放。

</div>

<div data-mb-exercise="ch17-ex02">

**17.2** 长为 $L$ 的圆周上取 $u(x)=\sin(2\pi x/L)$。求 $\int|u|$、$\int|u'|$ 的比值（以后者除以前者），与 $h$ 相比。为何不能从这个试函数读出（17.3）的最佳系数？

</div>

<div data-mb-exercise="ch17-ex03">

**17.3** 设光滑开区 $\Omega$ 的体积不超过半个 $M$。令 $h_\Omega$ 对 $\Omega$ 内紧含的正体积光滑开集取面积体积比的下确界。证明 $\Omega$ 的第一 Dirichlet Rayleigh 下确界不小于 $h_\Omega^2/4$，并说明 $h_\Omega\ge h(M)$。

</div>

<div data-mb-exercise="ch17-ex04">

**17.4** 把连通性去掉，设 $M$ 是两个闭连通分支的不交并，各有正体积。求 $h(M)$，并解释为什么此时“平均为零的 Rayleigh 下确界”不能改叫第一正特征值。

</div>

<div data-mb-exercise="ch17-ex05">

**17.5** 对 $p>1$ 使用正、负部的 $p$ 次方和 Hölder 不等式，证明中位数版本 $h(M)\|u-m\|_p\le p\|\nabla u\|_p$。不要先假设中位数和平均数相同。

</div>
