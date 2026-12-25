# 第六十一章　Hermitian 丛的 Chern 联络与射影切丛曲率

同一个向量场，在不同的全纯标架里有不同的系数。如果直接对系数微分，换标架时额外那一项会把结果搅乱；联络正是为抵消这项而设。此处还有一条不能丢的要求：平行比较要尊重 Hermitian 度量。两条要求合在一起，就把局部联络矩阵唯一地定下来了。取曲率的迹时，高秩问题又缩回到上一章的行列式线丛。

## 61.1　度量决定全纯标架中的联络矩阵

设 $Y$ 为复流形，$E\to Y$ 为秩 $r\ge1$ 的全纯向量丛，赋予光滑正定 Hermitian 度量 $h$。在局部全纯标架 $e=(e_1,\ldots,e_r)$ 中，以列 $v$ 表示截面 $ev$，写度量为 $\langle ev,ew\rangle=v^*H w$，其中 $H$ 是光滑正定 Hermitian 矩阵。联络局部表达为
$$
                     \nabla(ev)=e(dv+A v),
$$
这里 $A$ 是矩阵值一形式，需要用过渡公式保证换图后结果一致。要求联络的 $(0,1)$ 部分是由全纯标架定义的 $\bar\partial_E$，就等价于 $A$ 为 $(1,0)$ 型。要求尊重度量，经对任意 $v,w$ 的配对作微分并抵消 $dv,dw$ 后，等价于
$$
                              dH=A^*H+H A .
$$
上式的 $*$ 对形式系数取复共轭并转置矩阵，故 $A^*$ 为 $(0,1)$ 型。取 $(1,0)$ 部分，必有
$$
                                  A=H^{-1}\partial H .
\tag{61.1}
$$
反过来令 $A$ 为 (61.1)，则 $H A=\partial H$，取共轭转置即 $A^*H=\bar\partial H$，所以确实保度量。

若 $e'=eG$，过渡矩阵 $G$ 全纯可逆，$H'=G^*H G$，因此 $\partial G^*=0$ 给
$$
                   (H')^{-1}\partial H'
                         =G^{-1}A G+G^{-1}dG .
\tag{61.2}
$$
由 $v=Gv'$ 代入 $dv+A v$，右式正是所需的联络过渡规则。于是局部定义粘成唯一拥有这两条性质的联络，称为 **Chern 联络**。

## 61.2　曲率取迹就是行列式度量的二阶导数

将联络按外微分的带符号乘积法则延至 $E$-值形式。它在截面上施加两次时，涉及 $dv$ 的项相消，得到
$$
                  \nabla^2(ev)=e Rv,\qquad R=dA+A\wedge A ,
$$
其中楔积按矩阵乘法次序，如 $(A\wedge A)_{ij}=\sum_l A_{il}\wedge A_{lj}$。由 (61.2) 或由 $\nabla^2$ 的纤维线性可见 $R'=G^{-1}RG$。再由 $\partial H^{-1}=-H^{-1}(\partial H)H^{-1}$，
$$
                  \partial A=-A\wedge A,\qquad R=\bar\partial A .
\tag{61.3}
$$
所以曲率为 $(1,1)$ 型。行列式的微分公式（沿任一方向将其增量写为 $\det H\cdot\det(I+\varepsilon H^{-1}\dot H)$，一阶系数为 $\det H\,\operatorname{tr}(H^{-1}\dot H)$）给出 $\operatorname{tr}A=\partial\log\det H$。于是第一 Chern 形式在此约定下为
$$
      c_1(E,h)=\frac{i}{2\pi}\operatorname{tr}R
             =-\frac{i}{2\pi}\partial\bar\partial\log\det H .
\tag{61.4}
$$
分子中的 $i$ 是虚数单位。因曲率按共轭变换，迹给全局形式；也可直接检查换标架使 $\det H$ 乘 $|\det G|^2$，其对数项的混合复偏导为零。它是实闭 $(1,1)$ 形式：$\log\det H$ 为实函数，复共轭交换 $\partial,\bar\partial$，再利用两算子反交换与平方为零。行列式线丛的局部标架 $e_1\wedge\cdots\wedge e_r$ 的平方范数正是 $\det H$，这证明了 (61.4) 恰与[第五十一章](51_canonical_bundle_and_fubini_study_form.md)的线丛定义一致。

换成同一丛的另一度量 $\widetilde h$，其局部矩阵为 $\widetilde H$，则比值 $\det\widetilde H/\det H$ 因相同的换标架因子而给全局正光滑函数。于是两第一 Chern 形式相差
$$
               -\frac{i}{2\pi}\partial\bar\partial\log
                  \left(\det\widetilde H/\det H\right)
             = d\left(-\frac{i}{2\pi}\bar\partial\log
                  \left(\det\widetilde H/\det H\right)\right).
\tag{61.5}
$$
若需要实原形式，可取右边括号的实部。曲率形式可以因度量而改变，但其第一迹的 de Rham 类不变。

## 61.3　把 Fubini–Study 矩阵代进去

在 $\mathbb P^n$ 的标准仿射图，令 $S=1+\sum_j|z_j|^2$。对全纯切丛取由 $\log S$ 的正 Levi 形式给出的 Hermitian 度量；因换图势相差局部全纯函数的实部，这些 Levi 形式在各图上相合。第五十一章算出 $S^{-2}$ 是径向特征值，其他 $n-1$ 个是 $S^{-1}$，故切丛局部度量矩阵的行列式为 $S^{-n-1}$（原点也成立）。代入 (61.4)，在标准归一化下得到
$$
       c_1(T\mathbb P^n,h_{\mathrm{FS}})
          =(n+1)\frac{i}{2\pi}\partial\bar\partial\log S
          =(n+1)\omega_{\mathrm{FS}} .
\tag{61.6}
$$
对其对偶行列式，即典范丛，符号相反。于是同一个整数 $n+1$ 既可从[第六十章](60_projective_euler_sequence_and_vector_fields.md)的行列式线丛读到，也可从切丛的显式曲率矩阵取迹读到；前者确定丛，后者还给了一份具体的微分形式。

## 习题

<div data-mb-exercise="ch61-ex01">

**练习 61.1。** 在 $\mathbb P^n$ 的标准图上，对重言线丛 $\mathcal O(-1)$ 用 $H=S$ 求 Chern 联络形式与曲率，再对对偶线丛 $\mathcal O(1)$ 计算。核对两者的第一 Chern 形式符号。

</div>

<div data-mb-exercise="ch61-ex02">

**练习 61.2。** 对 Hermitian 全纯向量丛 $E,F$，给直和用正交直和度量，证明 $c_1(E\oplus F)=c_1(E)+c_1(F)$。若 $L$ 是 Hermitian 全纯线丛、$\operatorname{rank}E=r$，给张量积用乘积度量，证明 $c_1(E\otimes L)=c_1(E)+r c_1(L)$。

</div>

<div data-mb-exercise="ch61-ex03">

**练习 61.3。** 若将秩 $r$ 丛的度量乘上 $e^f$，其中 $f$ 为全局实光滑函数，求联络矩阵与第一 Chern 形式分别改变多少。说明后者在紧致闭复曲线上的积分为何不变。

</div>

<div data-mb-exercise="ch61-ex04">

**练习 61.4。** 在 $\mathbb C$ 上的平凡秩二丛取 $H=\operatorname{diag}(e^{|z|^2},e^{-|z|^2})$。求 $A,R,c_1$，说明此例为什么表明 $c_1=0$ 不等于 Chern 联络平坦。

</div>

<div data-mb-exercise="ch61-ex05">

**练习 61.5。** 对标准线性嵌入 $j:\mathbb P^m\hookrightarrow\mathbb P^n$（$1\le m<n$），求
$\int_{\mathbb P^m}j^*c_1(T\mathbb P^n,h_{\mathrm{FS}})\wedge\omega_{\mathrm{FS}}^{m-1}$。
再用练习 60.4 的切丛分裂，给两分量各选标准度量，从两者的第一 Chern 形式重新核对该积分。

</div>

[本章习题解答](SOLUTIONS.md#第六十一章)
