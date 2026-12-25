# 第一百一十八章　带线丛的 Kähler 恒等式与 Kodaira 消失

普通 Kähler 形式的两个 Dolbeault Laplace 算子可以相等，这依赖于复微分的反交换关系。但当微分作用在某个全纯线丛的值形式上时，一次再一次的协变微分会产生曲率。借助 Kähler 恒等式，这个曲率不再只是误差项；如果线丛曲率严格正，它反而能给某些类型的形式提供一个严格正的谱下界，从而使相应上同调消失。这个过程展示了几何中的正性如何通过解析估计进入全纯上同调。

## 118.1　带线丛的交换子恒等式

设 $X$ 为紧致 Kähler 流形，复维 $n$，度量及形式的规范同第六十四、六十五章。设 $L\to X$ 为赋有 Hermitian 度量的全纯线丛，记其 Chern 联络为 $D=D'+D''$，其中 $D''=\bar\partial_L$。使用第六十一章的曲率记号 $\Theta=D^2$，它是 $(1,1)$ 型的线丛自同态值形式。因为线丛秩一，可把它写成标量形式（乘恒等自同态），且
$$
                (D')^2=(D'')^2=0,\qquad
                D'D''+D''D'=\Theta\wedge(\cdot).
\tag{118.1}
$$
在 $L$-值形式上仍令 $\Lambda$ 为左楔乘 Kähler 形式的点态伴随。第六十五章的 Kähler 恒等式推广为
$$
                [\Lambda,D']=i(D'')^*,\qquad
                [\Lambda,D'']=-i(D')^*.
\tag{118.2}
$$
可在任意一点验证：先取 Kähler 正规坐标，再取局部全纯线丛标架，使该点的平方范数为 $1$ 且一阶导数为零。后一件事可由原标架乘非零全纯函数完成：其常数倍使范数归一，其全纯对数的一阶系数抵消原 $\partial\log h$ 的值。于是 Chern 联络的 $(1,0)$ 系数 $\partial\log h$ 在该点为零，且线丛度量的一阶导数也为零。在这一点，协变微分及形式伴随的读数与第六十五章的局部无系数计算相同（对形式和纤维度量的分部积分的一阶附加项均消失）。因而相同的楔乘、收缩交换子关系得到 (118.2)，并且可在任意点验证，故是全局恒等式。

## 118.2　Bochner–Kodaira–Nakano 曲率恒等式

令 $\Delta_{D'}=\{D',(D')^*\}$、$\Delta_{D''}=\{D'',(D'')^*\}$，其中 $\{A,B\}=AB+BA$。借 (118.2) 得
$$
 \begin{aligned}
       \Delta_{D''}-\Delta_{D'}
          &=-i\{D'',[ \Lambda,D']\}
                              -i\{D',[ \Lambda,D'']\}\\
          &=-i[\Lambda,D'D''+D''D']\\
          &=[i\Theta\wedge(\cdot),\Lambda].
 \end{aligned}
\tag{118.3}
$$
第二行由直接展开交换子得到：含 $\Lambda$ 夹在 $D',D''$ 中间的项完全抵消，剩下 $\Lambda(D'D''+D''D')-(D'D''+D''D')\Lambda$。第三行则代入 (118.1)。所以普通 Kähler 情形中的两个 Laplace 算子的差，恰好在带丛情形中变为一个零阶曲率算子。

对光滑 $L$-值形式 $u$，将 (118.3) 与 $u$ 配对并作全局积分，得
$$
      \|D''u\|^2+\|(D'')^*u\|^2
        =\|D'u\|^2+\|(D')^*u\|^2+
                         \langle[i\Theta\wedge,\Lambda]u,u\rangle_{L^2}.
\tag{118.4}
$$
这就是此处所需的紧无边界 Bochner–Kodaira–Nakano 恒等式。曲率项的符号不是任何类型上都相同；为了使用正曲率，需要明确计算它在不同次数上的特征值。

## 118.3　正曲率在 $(n,q)$ 形式上的作用

在一点取正交复余切基，使 $\omega=i\sum_j dz_j\wedge d\bar z_j$，并将实 $(1,1)$ 曲率形式酉对角化为 $i\Theta=i\sum_j\lambda_j dz_j\wedge d\bar z_j$。正线丛意味着每个 $\lambda_j>0$（等价于第一陈形式 $i\Theta/(2\pi)$ 严格正），紧致性给统一正下界 $\lambda_j\ge\mu>0$。

在复外代数上记 $L_j=i\,dz_j\wedge d\bar z_j\wedge(\cdot)$，$\Lambda_j=L_j^*$，则 $\Lambda=\sum_j\Lambda_j$。不同指标的次偶楔乘与收缩操作可交换。对于基形式 $dz^I\wedge d\bar z^J$，$[L_j,\Lambda_j]$ 的特征值为：

- 若 $j$ 同时在 $I,J$ 中，则为 $+1$：先收缩再补上原有的两个因子保持原式；反顺序为零。
- 若 $j$ 不在 $I,J$ 中，则为 $-1$：先补上再收缩保持原式；反顺序为零。
- 若恰在其中一个集合中，则两个顺序均为零。

所以 $[i\Theta\wedge,\Lambda]$ 在 $dz^I\wedge d\bar z^J$ 上的特征值是
$$
                     \sum_{j\in I}\lambda_j+
                         \sum_{j\in J}\lambda_j-\sum_{j=1}^n\lambda_j.
\tag{118.5}
$$
特别地 $p=n$ 时 $I$ 含全部指标，特征值为 $\sum_{j\in J}\lambda_j\ge q\mu$。因此 (118.4) 给 $(n,q)$ 形式上的估计
$$
                      \|D''u\|^2+\|(D'')^*u\|^2
                                 \ge q\mu\|u\|^2.
\tag{118.6}
$$

## 118.4　Kodaira 消失定理

**定理 118.1。** 设 $X$ 为紧 Kähler 流形，$L$ 为具有严格正曲率 Hermitian 度量的全纯线丛。则对每个 $q>0$，
$$
                              H_{\bar\partial}^{n,q}(X,L)=0,
                          \qquad H^q(X,K_X\otimes L)=0 .
\tag{118.7}
$$

**证明。** 使用紧 Hermitian 流形上带全纯向量丛的 Dolbeault Hodge 定理作为标准椭圆理论输入：每个 Dolbeault 上同调类有光滑调和代表，满足 $D''u=0$、$(D'')^*u=0$。这一输入与第六十六章的椭圆 Hodge 论证相同，带丛的 $\Delta_{D''}$ 最高阶符号仍为标量正椭圆算子乘纤维恒等；联络带来的项只是低阶的。对 $(n,q)$ 调和代表应用 (118.6)，左侧为零，而 $q\mu>0$，所以 $\|u\|^2=0$，$u=0$，证明第一式。典范丛的全纯局部标架是 $(n,0)$ 形式，故 $L$-值 $(n,q)$ 形式与 $K_X\otimes L$-值 $(0,q)$ 形式的 Dolbeault 复形自然对应（楔积次序可产生随次数的固定符号，不改变上同调）。由 Dolbeault 定理得到第二式。证毕。

这就是 Kodaira 消失定理的正线丛形式。我们证明的是由曲率估计推出的上同调消失，而不依赖代数几何中的嵌入定理；反之也不能把严格正曲率替换为任意半正或仅有非零迹的曲率而不检查 (118.6) 的正下界。

## 习题

<div data-mb-exercise="ch118-ex01">

**练习 118.1。** 当 $n=1$、$i\Theta=\lambda\omega$ 时，分别计算 $[i\Theta\wedge,\Lambda]$ 在 $(0,0),(1,0),(0,1),(1,1)$ 四种类型上的特征值。

</div>

<div data-mb-exercise="ch118-ex02">

**练习 118.2。** 若 $i\Theta=\lambda\omega$、常数 $\lambda>0$，用 (118.5) 写出该曲率交换子在任意 $(p,q)$ 类型上的系数；由 (118.4) 证明当 $p+q>n$ 时调和代表必为零。

</div>

<div data-mb-exercise="ch118-ex03">

**练习 118.3。** 若线丛度量改变为原度量乘 $e^f$（全局实光滑函数 $f$），说明第一陈形式如何变化；如果原曲率严格正，为什么充分小的 $C^2$ 度量扰动仍保持严格正曲率？

</div>

<div data-mb-exercise="ch118-ex04">

**练习 118.4。** 在 $\mathbb P^n$ 上，用 $K_X=\mathcal O(-n-1)$ 与 $\mathcal O(d)$ 对 $d>0$ 为正线丛的事实，证明 $H^q(\mathbb P^n,\mathcal O(k))=0$ 当 $q>0$ 且 $k\ge -n$。

</div>

<div data-mb-exercise="ch118-ex05">

**练习 118.5。** 说明当 $i\Theta$ 只有半正定性、在某些方向有零特征值时，(118.6) 的论证为什么可能失去严格正下界。以紧复环面上的平凡线丛说明不带严格正性时，一般的 $(n,q)$ 消失结论不成立。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十八章)
