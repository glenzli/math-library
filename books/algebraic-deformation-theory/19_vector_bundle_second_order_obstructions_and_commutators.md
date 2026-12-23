# 第十九章　两个一阶方向为何会在二阶打架

在双数底上，两个矩阵修正相乘时只剩各自的一阶项，因此不交换也不会妨碍拼接。再多留一层后，两个乘法路径的先后次序可能让结果不同。本章先把这种差写成自同态层的二阶障碍，再在两条曲线的积上给一个确实不能延伸的向量丛，而不只说明障碍群可能非零。检验只用四张图上的路径差，非零项可以逐一在 Laurent 系数中辨认。

## 19.1　小扩张中的加法修正要经过旧过渡

沿用第十八章的 $X,E$ 和覆盖。设 $R'\twoheadrightarrow R$ 的核 $I$ 满足 $\mathfrak m_{R'}I=0$，因此 $I^2=0$。给定 $E_R$ 及其过渡 $g_{ij}$，取可逆矩阵提升 $\widetilde g_{ij}$：任意矩阵逐项提升，其行列式模 $I$ 可逆，而幂零理想上的单位可回升为单位，所以该提升可逆。反向过渡取逆。以下相对提升包含一个与 $E_R$ 的指定还原同构，比较它们时必须保持此同构。

对 $i<j<\ell$，定义交集上的偏差
$$
\widetilde g_{ij}\widetilde g_{j\ell}=(1+c_{ij\ell})\,\widetilde g_{i\ell}.
\tag{19.1}
$$
矩阵 $c_{ij\ell}$ 的系数落在 $I$，在第 $i$ 张图上表示 $\mathcal E nd(E)\otimes_k I$ 的截面。修正 $1+b$ 的复合对应加法，因为 $I^2=0$，但它和 $\widetilde g_{ij}$ 交换时必须使用共轭：
$$
\widetilde g_{ij}(1+b)\widetilde g_{ij}^{-1}=1+\operatorname{Ad}_{ij}(b).
$$
后一式只用旧过渡 $g^0_{ij}$，因为高阶系数乘 $I$ 为零。

**定理 19.1（障碍、提升与自同构）。** $c$ 给一个 $H^2(X,\mathcal E nd(E))\otimes_k I$ 中的类；它为零恰在存在相对提升时。若存在，相对提升的同构类受 $H^1(X,\mathcal E nd(E))\otimes_k I$ 自由传递作用，任一提升中还原为恒等的自同构群是 $H^0(X,\mathcal E nd(E))\otimes_k I$ 的加法群。

**证明。** 在四重交上按两种括号计算 $\widetilde g_{ij}\widetilde g_{j\ell}\widetilde g_{\ell t}$。在第 $i$ 张图中，第一种修正是 $c_{ij\ell}+c_{i\ell t}$，另一种是 $\operatorname{Ad}_{ij}(c_{j\ell t})+c_{ijt}$。由结合律两者相等，这正是 $\delta c=0$。将提升替换为 $(1+b_{ij})\widetilde g_{ij}$，代入 (19.1) 后修正变为
$$
c'_{ij\ell}=c_{ij\ell}+b_{ij}+\operatorname{Ad}_{ij}(b_{j\ell})-b_{i\ell}
=(c+\delta b)_{ij\ell}.
$$
故提升选择不改上同调类。若改旧框架，就先抬升框架变换，在 (19.1) 中它把偏差改成同一自同态的新坐标矩阵。细化覆盖后限制仍是同样的偏差截面；若要重排三个指标，由 (19.1) 乘反向过渡得交换相邻两个指标等于取负，再把矩阵运输到新的首图。因此通常的交错 Čech 限制适用，仿射覆盖的比较定理使这个类与覆盖无关。

若类为零，选 $b$ 使 $\delta b=-c$，使所有过渡精确相合，就能粘合。反之若有实际提升，第十八章的局部框架提升结论使它的过渡成为一组还原到原框架的精确过渡，故障碍为零。固定一组精确过渡后，其余相差的修正恰为 $\delta b=0$。保持指定还原同构的图上变换为 $1+v_i$，使 $b$ 改变一个负边界。对固定过渡，同一个计算给 $\delta v=0$，即全局自同态。由仿射 Čech 比较及 $I$ 有限维，系数在每个次数都可把 $I$ 张量移到上同调之后，得到所述结论。$\square$

## 19.2　一个平方项可以直接从矩阵乘法读出

取 $E=\mathcal O_X^r$，固定全局框架，则 $\operatorname{Ad}_{ij}$ 都为恒等。一阶形变由 $g_{ij}=1+\varepsilon b_{ij}$ 给出，满足 $\delta b=0$。欲提升到 $k[\varepsilon]/(\varepsilon^3)$，可先在递增的指标对上取同样的线性式作为提升，并在反向取逆。对三个递增指标，(19.1) 的误差为
$$
c_{ij\ell}=\varepsilon^2 b_{ij}b_{j\ell}.
\tag{19.2}
$$
事实上前两个矩阵乘积与第三个矩阵的一阶项相同，因 $b_{ij}+b_{j\ell}=b_{i\ell}$；额外的二次项就是 $b_{ij}b_{j\ell}$，再除以第三个矩阵时它不再改变。这个二阶余循环是用矩阵乘法计算的 Čech 杯平方：对一阶上链 $b,b'$，规定 $(b\smile b')_{ij\ell}=b_{ij}b'_{j\ell}$，那么 (19.2) 是它对自身的乘积。即便特征是二，这个乘积公式也不需要除以 $2$。

## 19.3　在两条曲线的积上检测一个非零障碍

取 $\operatorname{char}k\ne2$，令 $C$ 为第十六章的光滑双覆盖曲线，两张图记 $U_0,U_1$，交记 $U_\ast$。取另一份曲线 $D$，两张图记 $V_0,V_1$，交记 $V_\ast$。用 $p=x^{-1}y$ 表示 $U_\ast$ 上第一份曲线的函数，$q$ 表示 $V_\ast$ 上第二份的对应函数。按第十六章的 Laurent 计算，它们在下述两个商空间中各有非零类：
$$
Q_C=\frac{\Gamma(U_\ast,\mathcal O_C)}
{\Gamma(U_0,\mathcal O_C)+\Gamma(U_1,\mathcal O_C)},\qquad
Q_D=\frac{\Gamma(V_\ast,\mathcal O_D)}
{\Gamma(V_0,\mathcal O_D)+\Gamma(V_1,\mathcal O_D)} .
$$
分母中的函数先限制到交集。注意这里用的是第十六章计算中的函数系数，因那一章的切层恰好有全局生成元，并非把导子本身当成函数。

在 $X=C\times_k D$ 上取 $E=\mathcal O_X^2$ 和四张图 $U_i\times V_j$。记 $A=E_{11}$、$B=E_{12}$，所以 $AB-BA=E_{12}$。横向过渡（图 $(1,j)$ 到 $(0,j)$）取 $H_j=1+\varepsilon Ap$，纵向过渡（$(i,1)$ 到 $(i,0)$）取 $V_i^{\mathrm{mat}}=1+\varepsilon Bq$。这给出一个真实的一阶形变：在任意两图之间的修正可写成两个方向的有号和，逆向取负，方向不变时取零。每个方向单独满足一次差分，故总和在任何三张图上也满足一次差分；用第十八章可粘合。特别，在四重交上横纵两个产品在一阶相等。

若它能提升到三次截断底，则可抬升四张图的指定平凡框架。横、纵过渡必分别写作
$$
\widetilde H_j=1+\varepsilon Ap+\varepsilon^2 h_j,\qquad
\widetilde V_i=1+\varepsilon Bq+\varepsilon^2 v_i .
$$
其中 $h_j$ 在 $U_\ast\times V_j$ 上正则，$v_i$ 在 $U_i\times V_\ast$ 上正则。四重交上，从 $(1,1)$ 到 $(0,0)$ 的两条路必须相等：
$\widetilde H_0\widetilde V_1=\widetilde V_0\widetilde H_1$。比较 $\varepsilon^2$ 系数给
$$
0=h_0-h_1+v_1-v_0+(AB-BA)pq.
\tag{19.3}
$$
看 $(1,2)$ 元。设 $L=\Gamma(U_\ast,\mathcal O_C)$、$L'=\Gamma(V_\ast,\mathcal O_D)$，$S_C,S_D$ 为上面两分母。四重交是仿射积，其坐标环是 $L\otimes_k L'$。前四项的 $(1,2)$ 元之和属于 $L\otimes_k S_D+S_C\otimes_k L'$。取商后得到 $Q_C\otimes_k Q_D$：例如依次在两个因子中取商，由张量的右正合性得到该等式。而最后一项变成 $[p]\otimes[q]\ne0$，因为域上两个非零向量的简单张量非零（可分别取一个线性泛函把它们送为一）。这与 (19.3) 矛盾。于是此一阶形变真的无法提升。这里不必先调用一般 Künneth 公式；四张图的相容性已经足以看见障碍。

关于更一般的向量丛或平坦层形变，可对照 [Nitin Nitsure，Deformation Theory for Vector Bundles](https://qgm.au.dk/fileadmin/www.qgm.au.dk/Events/2014/Notes_Nitsure.pdf)。本章只固定底概形，且把结论限制在局部自由层及所说明的小扩张。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 保持两曲线的积与横向过渡 $1+\varepsilon Ap$，但把纵向过渡取为恒等。构造这个一阶形变到三次、再到任意 $k[\varepsilon]/(\varepsilon^n)$（$n\ge2$）的提升。说明逆矩阵为什么存在，不必使用阶乘的倒数。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 在第19.3节的例子中改用任意交换的两个常矩阵 $A,B$。证明直接选取横纵提升 $1+\varepsilon Ap$、$1+\varepsilon Bq$ 就能在每个截断阶数上拼接。一定要检查如何定义两个指标都改变的过渡。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 对第19.3节原本不能提升的秩二向量丛，写出其一阶行列式丛的横、纵过渡，并直接给出行列式丛到第三次截断底的提升。解释为何这不与秩二丛的障碍矛盾。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 在平凡丛上，已知 $\delta b=0$。不用定理 19.1，仅从有序四元指标上的交错微分，验证 $d_{ij\ell}=b_{ij}b_{j\ell}$ 满足 $\delta d=0$；推导中不要交换两个矩阵的顺序。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 保持原来的不交换矩阵 $A,B$，但把横向函数 $p$ 改为 $p'=x^{-2}y$。给出一阶换框架把横向过渡变成恒等，再证明该一阶形变可以提升到三次截断底。说明此改动在第19.3节的商空间中改变了什么。

</div>
