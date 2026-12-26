# 第一百三十三章　局部反射、统一反射与一致性的不同强度

第45章的 Löb 定理涉及某个固定句子的反射断言，第132章则把一致性作为额外公理反复迭代。还有更广的反射公理模式，要求理论内部证明的句子在外层理论中成立；它与标准模型上的可靠性以及一阶 $\omega$ 一致性有紧密关系。本章区分这些含义并给出它们在标准语义和算术证明层面之间的确切关系。

## 133.1 局部反射的标准意义

设 $T$ 是继承 PA 且带标准证明谓词的递归可枚举数论理论。对某类算术句子 $\mathcal F$，称局部反射模式为
$$
\operatorname{Rfn}_{\mathcal F}(T)=
\{\operatorname{Prov}_T(\ulcorner A\urcorner)\to A:A\in\mathcal F\}.
$$
这是外部按句子逐个给出的公理集合。取全部算术句子时简记 $\operatorname{Rfn}(T)$；取一块存在加有界矩阵的句子时记 $\operatorname{Rfn}_{\Sigma^{\mathrm{p}}_1}(T)$。为确保可有效枚举，后者可直接取具有一块存在语法形状的合法句子，而非要求判定所有语义等价类的公式。

**定理 133.1（标准局部反射恰是相应可靠性）。** 标准自然数结构 $\mathbb N$ 满足 $\operatorname{Rfn}_{\mathcal F}(T)$，当且仅当 $T$ 对属于 $\mathcal F$ 的每个定理均标准可靠，即
$$
\forall A\in\mathcal F\ (T\vdash A\Longrightarrow\mathbb N\models A).
$$

**证明。** 固定任意句子 $A$。标准证明谓词的意义为 $\mathbb N\models\operatorname{Prov}_T(\ulcorner A\urcorner)$ 当且仅当存在一份实际的有限 $T$ 证明，亦即 $T\vdash A$。于是标准模型中的蕴涵 $\operatorname{Prov}_T(\ulcorner A\urcorner)\to A$ 为真，当且仅当 $T$ 没有证明 $A$ 或者 $A$ 在标准模型中真。这正是所写的标准可靠性条件对该句子的实例。对 $\mathcal F$ 内每个句子作外部判断得到等价。

应特别区分三项不同的断言：标准模型满足每条反射公理、外层理论证明每条反射公理、以及 $T$ 自身证明某条固定反射实例。第45章 Löb 定理给 $T\vdash(\operatorname{Prov}_T(\ulcorner A\urcorner)\to A)$ 当且仅当 $T\vdash A$，但这并没有否定标准可靠理论的局部反射模式在标准模型中全真。一个真句仍然可能是 $T$ 无法证明的句子。

**推论 133.2（反射扩张保持标准可靠）。** 若 $T$ 本身标准可靠，则 $T+\operatorname{Rfn}(T)$ 仍标准可靠，且在标准编码下严格强于 $T$。

**证明。** 定理 133.1 说明其全部新增反射公理在标准模型真，旧公理也真，故扩张仍标准可靠。取 $A=\bot$，对应反射公理为 $\operatorname{Prov}_T(\ulcorner\bot\urcorner)\to\bot$。PA 证明 $\neg\bot$，所以这条公式在 PA 内等价于 $\neg\operatorname{Prov}_T(\ulcorner\bot\urcorner)$，即 $\operatorname{Con}(T)$。新理论证明它；旧理论一致且可枚举，依第45章不能证明自身一致性。所以扩张严格。

## 133.2 参数统一反射与逐个标准实例

对一个有自由数变量 $x$ 的算术公式 $\varphi(x)$，使用可计算代换函数 $s_\varphi(n)=\#\varphi(\bar n)$。按第44章用其标准图公式 $D_\varphi^{\mathrm{sub}}(x,z)$ 表示。必须区分它与第122章的最小见证函数图；这里的输出是句子代码。统一证明断言写为
$$
B_\varphi(x):=\exists z\,
  (D_\varphi^{\mathrm{sub}}(x,z)\land\operatorname{Prov}_T(z)).
$$
对于每个标准代入值 $n$，这个算术句子表达的正是「$\varphi(\bar n)$ 有一份实际 $T$ 证明」；对非标准赋值的内部语义则由选定的算术公式决定。

定义对应的统一反射实例为
$$
\operatorname{RFN}_{\varphi}(T)=
\forall x\,(B_\varphi(x)\to\varphi(x)).
$$
多变量版本通过固定有限元组的同步数码代换同理构造。与局部反射区别在于：一个统一实例以单个无界全称量词覆盖所有内部取值，而一组局部实例只按外部标准数码逐个列出公式。

**命题 133.3（关于给定公式的标准语义等价）。** 对任一固定的 $\varphi(x)$，标准自然数模型满足统一反射实例当且仅当标准模型满足每个标准局部实例
$$
\operatorname{Prov}_T(\ulcorner\varphi(\bar n)\urcorner)
                 \to\varphi(\bar n)\qquad(n\in\mathbb N).
$$

**证明。** 在标准结构中，公式 $D_\varphi^{\mathrm{sub}}(n,z)$ 对每个标准输入 $n$ 恰有一个真实输出 $z=s_\varphi(n)$，由有效代换函数的表示正确性得到。因此 $B_\varphi(n)$ 的真假与 $\operatorname{Prov}_T(\overline{s_\varphi(n)})$ 一致。这使全称公式内部的蕴涵在每个标准输入处恰等于相应局部实例的真值。标准模型的全部元素都是这些标准数码的解释，因此统一反射全称成立恰当且仅当每个局部句子为真。

在证明层面，若外层理论包含 PA，并已证明统一反射句，可以对任一固定标准数码实例化，再用第44章代换图对该标准输入的可验证性，取得相应的局部反射证明。但仅给外部无限多条局部证明，不能直接在一阶演算中通过有限规则将它们合成统一反射句。这种区别与 $\omega$ 规则的动机一致（参见第52章）：$\omega$ 规则容许从全部外部标准实例推出全称，而通常有限证明规则没有这样一个无限前提操作。此处并不宣称某两个特定反射理论一定在证明强度上不同；若要证明这样的严格性，需要另外展示可证性差异。

## 133.3 $\omega$ 一致性蕴涵标准单块存在可靠性

**定义 133.4。** 称经典算术理论 $T$ 为 $\omega$ 一致的，如果不存在某个只有一个自由变量的算术公式 $\psi(x)$，使得同时有
$$
T\vdash\exists x\,\psi(x)
\qquad\text{且}\qquad
T\vdash\neg\psi(\bar n)\quad\text{对每个外部 }n\in\mathbb N.
$$
这里要求的所有标准实例的证明是外部的一族证明，不一定能统一转换成一个 $T$ 内的无界全称反例句。若理论不一致，它可推出任意句子，显然也能得到此类模式，因此 $\omega$ 一致蕴涵普通一致。

称 $T$ 是标准 $\Sigma^{\mathrm{p}}_1$ 可靠的，若 $T$ 证明的每个实际形如 $\exists \bar x\,\theta(\bar x)$ 的句子（$\theta$ 有界）都在标准自然数中真。

**定理 133.5。** 对包含 PA 的理论，$\omega$ 一致蕴涵标准 $\Sigma^{\mathrm{p}}_1$ 可靠。标准可靠又蕴涵 $\omega$ 一致。

**证明。** 先证后半句。若 $T$ 标准可靠而有定义 133.4 的模式，则标准自然数满足存在句，故有一个标准整数 $m$ 见证 $\psi$；对标准 $m$ 的反例句 $\neg\psi(\bar m)$ 又是 $T$ 的定理而标准真，矛盾。所以 $T$ 为 $\omega$ 一致。

再假设 $T$ 为 $\omega$ 一致，反设其证明一条标准为假的 $\Sigma^{\mathrm{p}}_1$ 句子。如果该句为无界存在一个变量的形式 $\exists x\,\theta(x)$，$\theta$ 有界，则每个标准 $n$ 都使 $\theta(\bar n)$ 假。第131章定理 131.2 给 PA 对每个这样的标准实例的反证，因此 $T$ 也证明每个 $\neg\theta(\bar n)$；与存在句证明组成 $\omega$ 不一致模式，矛盾。

一般有限多变量存在式 $\exists x_1\cdots\exists x_r\,\theta(\bar x)$ 也可化入定义中的单变量模式，而不必调用编码后仍处于同一层的额外结果。取公式
$$
\psi(t)=\exists x_1\le t\cdots\exists x_r\le t\,\theta(\bar x),
$$
它仍有界。PA 能证明原存在式蕴涵 $\exists t\,\psi(t)$：若有有限元组见证，取 $t=x_1+\cdots+x_r$，算术非负性与序加法相容性保证每个坐标都不超过 $t$；对每个固定元组长度这是一条有限算术推导。故 $T$ 证明该单变量存在式。与此同时原存在句在标准模型假，所以没有任何标准界 $n$ 使 $\psi(\bar n)$ 成立；由定理 131.2，PA 因而 $T$ 逐个证明反例 $\neg\psi(\bar n)$。仍违反 $\omega$ 一致。若存在块为空，句子本身有界且假，PA 证明其否定，已违反普通一致性。故所有情况均排除，得到标准 $\Sigma^{\mathrm{p}}_1$ 可靠。

这里两条蕴涵的证明都精确使用标准数的性质，并没有把 $\omega$ 一致直接理解为全部一阶真理可靠性。

## 133.4 普通一致性并不保证弱反射可靠

利用第45、132章的例子，可以同时区分普通一致性、$\omega$ 一致性与标准 $\Sigma_1$ 可靠性，并展示添加反射可能不安全。

**命题 133.6。** 假设 PA 一致，令 $S=\mathrm{PA}+\neg\operatorname{Con}(\mathrm{PA})$。则 $S$ 一致，但不是 $\omega$ 一致，也不是标准 $\Sigma_1$ 可靠的。在第132章兼容证明编码下，$S+\operatorname{Rfn}(S)$ 不一致。

**证明。** 一致性来自第45章第二不完备性的演绎定理论证（或命题 132.5）。因为 PA 实际一致，故没有任何实际有限证明码 $n$ 满足 $\operatorname{Prf}_{\mathrm{PA}}(n,\ulcorner\bot\urcorner)$。标准证明关系的每份固定数字实例可验证，因此 PA 证明每个
$$
\neg\operatorname{Prf}_{\mathrm{PA}}(\bar n,\ulcorner\bot\urcorner).
$$
而 $S$ 的新增公理 $\neg\operatorname{Con}(\mathrm{PA})$ 经典等价于 $\operatorname{Prov}_{\mathrm{PA}}(\ulcorner\bot\urcorner)$，即 $\exists x\,\operatorname{Prf}_{\mathrm{PA}}(x,\ulcorner\bot\urcorner)$。于是关于证明编号 $x$ 恰出现定义 133.4 的 $\omega$ 不一致模式。标准可证性关系采用第44章的 $\Sigma_1$ 表示，故 $S$ 证明这条标准为假的 $\Sigma_1$ 存在句，直接见证它不具相应可靠性。若将证明谓词写成显式一块存在加有界矩阵的标准编码形式，同一结论由该形式的 标准语义为假 得到；这里不随意替换不保证内部等价的不同证明谓词。

最后由命题 132.5，在所选兼容编码下 $S$ 能证明 $\neg\operatorname{Con}(S)$。而局部反射的矛盾句 $\bot$ 实例恰推出 $\operatorname{Con}(S)$（推论 133.2 的该部分仅使用命题推理）。所以加入全反射模式后产生矛盾。这并不与定理 133.1 不相容：定理说标准可靠性与标准反射真值等价；$S$ 虽一致，却不满足标准可靠性，故不能应用可靠理论的扩张保持结论。

总之，普通一致性排除的是有限形式反证，$\omega$ 一致还排除由全部标准反例与一个存在断言构成的失配；弱可靠性约束特定层的标准真值，完整标准可靠性则足以保证一致性扩张和全部局部反射扩张保持真实。这些性质处于不同层次，不应以同一个「无矛盾」标签混用。

## 习题

[查看本章题解](SOLUTIONS.md#第一百三十三章)

<div data-mb-exercise="ch133-ex01">

**练习 133.1。** 对固定句子 $A$，若 $T$ 不证明 $A$，其局部反射公式在标准模型中的真值是什么？如果 $A$ 标准为假但 $T$ 证明了它，又是什么真值？

</div>

<div data-mb-exercise="ch133-ex02">

**练习 133.2。** 写出全局部反射模式中针对 $\bot$ 的实例，并证明它在 PA 内等价于 $\operatorname{Con}(T)$。为何标准可靠的 $T$ 加全部局部反射后严格增强？

</div>

<div data-mb-exercise="ch133-ex03">

**练习 133.3。** 对有自由变量的公式 $\varphi(x)$，从统一反射实例取得标准 $n=4$ 的局部实例，说明代换函数图公式为什么需要使用固定标准输入的表示正确性。是否可以直接逆转有限证明步骤由所有局部证明取得统一句？

</div>

<div data-mb-exercise="ch133-ex04">

**练习 133.4。** 若 $T$ 证明一个标准为假的句子 $\exists u\exists v\,\theta(u,v)$，其中 $\theta$ 有界，构造一个单自由变量公式 $\psi(t)$ 来证明 $T$ 不是 $\omega$ 一致的。

</div>

<div data-mb-exercise="ch133-ex05">

**练习 133.5。** 对 $S=\mathrm{PA}+\neg\operatorname{Con}(\mathrm{PA})$，在假设 PA 一致和兼容证明编码下，列出它的一致性、$\omega$ 一致性、标准 $\Sigma_1$ 可靠性以及加入 $\operatorname{Rfn}(S)$ 后的一致性情况。说明依据。

</div>
