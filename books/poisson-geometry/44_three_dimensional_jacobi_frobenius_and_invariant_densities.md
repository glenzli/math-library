# 第四十四章　三维叉积括号什么时候真是 Poisson，又什么时候能保体积

第1章的球面括号只要把位置向量换掉，就能得到很多看起来很像的式子。其中有些仍满足 Jacobi，有些则不满足。三维的特殊之处，是可以把整个括号装进一个向量场，再用一个旋度点积判断 Jacobi。进一步看，这个点积只要求叶的切平面可积分；若希望所有 Hamilton 流一起保某份体积，还有一道更强的检验。

## 44.1　坐标 Jacobiator 正好是一个旋度点积

取定向 Euclidean 开集 $U\subset\mathbb R^3$，光滑向量场 $B$ 定义括号
$$
    \{f,g\}_B=B\cdot(\nabla f\times\nabla g),\qquad
             X_f(g)=\{f,g\}_B,\quad X_f=B\times\nabla f.
\tag{44.1}
$$
它反对称且满足双边乘积法则。记 $\alpha=B_1dx_1+B_2dx_2+B_3dx_3$。

**定理 44.1（三维 Jacobi 与 Frobenius 判据）。** 式 (44.1) 是 Poisson 括号，当且仅当 $B\cdot(\nabla\times B)=0$，等价于 $\alpha\wedge d\alpha=0$。在 $B$ 不为零的区域，这又等价于平面场 $B^\perp=\ker\alpha$ 可局部积分成曲面。

**证明。** 对坐标，有 $\{x_2,x_3\}_B=B_1$、$\{x_3,x_1\}_B=B_2$、$\{x_1,x_2\}_B=B_3$。于是坐标 Jacobiator 是
$$
       \sum_i B\cdot(e_i\times\nabla B_i)=-B\cdot(\nabla\times B).
$$
第1章的坐标判据说明这唯一的坐标分量是否为零就足以判断全部 Jacobi。另一方面直接展开外积得 $\alpha\wedge d\alpha=(B\cdot\nabla\times B)\,dx_1\wedge dx_2\wedge dx_3$。在非零区域，Frobenius 判据正是 $\alpha\wedge d\alpha=0$；Hamilton 向量的像为 $B^\perp$，这给出正则辛叶的切向空间。$\square$

在这样的正则小邻域里，叶可以写为同一个局部函数 $C$ 的水平集，$dC\ne0$。所以 $\alpha$ 为 $\lambda\,dC$，其中 $\lambda$ 光滑且处处非零；选择 $C$ 的符号后可使 $\lambda>0$。此时 $C$ 是局部 Casimir。这个论证在 $B=0$ 的点失去秩条件，也不保证不同邻域的局部势能接成一个全局实函数。

## 44.2　所有 Hamilton 流共同保体积的条件更强

令 $\rho(x)>0$ 光滑，考察体积 $\rho\,dx_1dx_2dx_3$。

**命题 44.2（三维不变密度的旋度条件）。** 所有 Hamilton 局部流保持这份体积，当且仅当
$$
                     \nabla\times(\rho B)=0,
        \qquad\text{也就是 }d(\rho\alpha)=0 .
\tag{44.2}
$$

**证明。** 由散度与叉积恒等式，
$$
       \rho\,\operatorname{div}_{\rho\,dx} X_f
          =\nabla\cdot[(\rho B)\times\nabla f]
          =\nabla f\cdot\nabla\times(\rho B).
$$
右侧若对所有 $f$ 为零，取三个坐标即可得旋度为零；反向显然。散度为零等价于局部流保持该体积。这也给第8章通用模向量公式的三维形式。$\square$

若局部已经写作 $B=\lambda\nabla C$ 且 $\lambda>0$，可取 $\rho=1/\lambda$；若在整个区域找不到正的积分因子，局部保体积结论不能自动拼到全局。反过来，即使已有一份全局不变体积，$\rho\alpha$ 也只是闭，未必恰当。

**一个环面例子。** 沿用同样的公式到平坦三环面，取常向量 $B=(1,\sqrt2,0)$。它有明显的不变均匀体积；但若 $C$ 是全局周期 Casimir，则 $B\times\nabla C=0$。在 Fourier 模态 $k\in\mathbb Z^3$ 上有 $(B\times k)\widehat C(k)=0$。不存在非零整数向量平行于 $B$，故 $C$ 只能是常数。局部的叶坐标在这里并没有变成全局 Casimir。

## 习题

<div data-mb-exercise="ch44-ex01">

**44.1　用旋度重算早期反例。** 取 $B(x_1,x_2,x_3)=(0,x_1,1)$。求 $B\cdot\nabla\times B$ 和坐标 Jacobiator，核对第1章的符号。

</div>

<div data-mb-exercise="ch44-ex02">

**44.2　一整张零秩面未必破坏保体积。** 取 $B=(0,0,x_3)$。判断 Jacobi、正则叶的位置，并说明均匀体积是否由所有 Hamilton 流保持。零秩面上的叶是什么？

</div>

<div data-mb-exercise="ch44-ex03">

**44.3　找遍所有正的不变密度。** 在 $\mathbb R^3$ 上取 $B=(0,0,e^{x_1})$，解 (44.2) 求全部光滑正密度，并给出一个非平凡 Casimir。

</div>

<div data-mb-exercise="ch44-ex04">

**44.4　只有整数方向能给全局周期 Casimir。** 在平坦三环面上分别取 $B=(1,2,0)$ 与 $B=(1,\sqrt2,0)$。前者构造一个非恒定的周期 Casimir；后者用 Fourier 系数解释为何仿照前者的实线性叶坐标不能给非恒定周期 Casimir。

</div>

<div data-mb-exercise="ch44-ex05">

**44.5　零秩点上的旋度为零仍不够。** 在跨过 $x_1=0$ 的开长方体中取 $B=(0,0,x_1^2)$。说明 Jacobi 成立，且均匀体积的模向量在退化平面上为零；再证明不存在定义在该长方体上的光滑正不变密度。

</div>

[查看本章题解](SOLUTIONS.md#第四十四章)
