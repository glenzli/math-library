# 第一百一十七章　有界量词怎样被归并到一个无界量词块

第一百一十五章使用容许有界量词闭包的正类与负类，而第一百一十六章只需要一块无界存在位于公式开头的归纳模式。这两种形式定义看上去相近，却不能不加证明就把前者改写成后者。本章在有界汇集实例这个确切前提下，构造正类公式的单块存在规范形，继而用经典对偶处理负类并核对相应归纳模式。

## 117.1 生成类与前束类

记 $\Delta_0$ 为第一百一十四章的有界公式。定义正类 $\mathcal C_+$ 为从 $\Delta_0$ 出发，反复使用以下有限操作形成的公式：

- 两个同类公式的合取、析取；
- 无界存在量词；
- 有界存在和有界全称量词，界项不含被绑定变量。

定义负类 $\mathcal C_-$ 为相同生成过程，但将允许的无界存在变为无界全称。两类都包括全部有界公式；否定只直接用在有界矩阵中，或者通过经典逻辑等价化为允许的代表。相应的单块类 $\Sigma^{\mathrm{p}}_1$ 与 $\Pi^{\mathrm{p}}_1$ 是分别形如
$$
\exists \bar u\,\theta(\bar x,\bar u),
\qquad
\forall \bar u\,\theta(\bar x,\bar u)
$$
的公式及底理论下的等价代表，其中 $\bar u$ 固定有限长度，$\theta$ 有界。包括空元组的情形（矩阵本身）。

所有以下规范化结论均在集合 $\mathcal B$ 的模型中理解，其中 $\mathcal B$ 包含本书离散序底理论以及定理 116.2 所陈述的全部有界矩阵见证汇集实例。它可以由 $I\Sigma^{\mathrm{p}}_1$ 得到，但规范化本身只需要汇集实例。允许有界 $\le\tau$ 的情况可用 $<S\tau$ 替代，因底理论保证 $x<S\tau$ 当且仅当 $x\le\tau$。故只需分析严格界的情形。

## 117.2 正类的规范化

**定理 117.1（正类单块存在规范形）。** 对每一个 $\varphi(\bar x)\in\mathcal C_+$，都可以从其有限语法树构造一个单块存在公式 $\exists\bar u\,\theta(\bar x,\bar u)$，其中 $\theta\in\Delta_0$，并且两式对每个 $\mathcal B$ 模型中的全部参数赋值真值一致。

**证明。** 对生成 $\varphi$ 的语法树作归纳，并在任何合并步骤将绑定变量改名为新鲜而互异的变量，避免意外捕获。若 $\varphi$ 已有界，取空见证元组即可。

若两个直接子式分别等价于 $\exists\bar u\,\alpha$ 和 $\exists\bar v\,\beta$（有界矩阵），且各自见证变量不在另一矩阵自由出现，则合取等价于
$$
\exists\bar u\,\exists\bar v\,(\alpha\land\beta).
$$
其证明在左到右方向分别取各自见证并合并成元组，右到左方向从同一元组立即得到两个存在式。析取也等价于
$$
\exists\bar u\,\exists\bar v\,(\alpha\lor\beta).
$$
若左式某一分支成立，取该分支的实际见证，另一分支的见证变量任意解释为零即可，不会影响成立分支的矩阵；反方向从析取矩阵真值为真得至少一个真分支，从相应见证推出原析取。零的存在保证了论域非空，且空元组无需补值。两种新矩阵都保持有界。

若操作是无界存在 $\exists x\,\psi(x,\bar z)$，子式规范成 $\exists\bar u\,\theta(x,\bar z,\bar u)$ 后，只需把 $x$ 和 $\bar u$ 合在同一个无界存在块内。

若操作是有界存在 $\exists x<\tau(\bar z)\,\psi(x,\bar z)$，子式规范化后用
$$
\exists x\,\exists\bar u\,
  (x<\tau(\bar z)\land \theta(x,\bar z,\bar u)).
$$
从原有界存在式取出输入及见证得到右式，反之矩阵合取的第一项重新确认该输入满足原界。矩阵仍有界。也可对已经规范化的见证块保持不动，只将本有界存在留在矩阵内；上述写法给出一份直接合法的构造，已足以证明定理。

最后是关键一步：有界全称 $\forall x<\tau(\bar z)\,\psi(x,\bar z)$。归纳假设把它改为 $\forall x<\tau\,\exists\bar u\,\theta(x,\bar z,\bar u)$，其中界项的解释只取决于外部参数，且不含 $x$ 或新鲜见证变量。用有界矩阵汇集（元组版本）有
$$
\begin{aligned}
&\forall x<\tau\,\exists\bar u\,\theta(x,\bar z,\bar u)\\
&\qquad\Longleftrightarrow
\exists b\,\forall x<\tau\,
 \exists u_1<b\cdots\exists u_r<b\,
 \theta(x,\bar z,\bar u).
\end{aligned}
$$
左到右是汇集，右到左舍去见证上界即可。若 $\bar u$ 为空，两边直接都等价于原有界全称（取 $b=0$），故零元组不需另加公理。右式只有 $b$ 是外层无界存在变量，之后全是有界量词和有界矩阵，满足规范形。有限语法树的所有情况已覆盖，归纳完成。

这个过程指出了规范化的逻辑成本究竟在哪一步。合取、析取和存在量词的处理主要用普通经典逻辑；将「对有界范围内所有输入都存在见证」变为共同存在见证上界才用到汇集。特别是允许有界全称嵌套若干层时，每一层的对应矩阵已由下层规范化得到，可以继续调用有界矩阵汇集，不需要对任意复杂公式提前假设汇集。

## 117.3 负类的对偶规范化

**推论 117.2（负类单块全称规范形）。** 对每一个 $\varphi\in\mathcal C_-$，可以在同一底理论 $\mathcal B$ 的所有模型中将它等价为 $\forall\bar u\,\theta(\bar x,\bar u)$，其中 $\theta$ 有界。

**证明。** 将否定 $\neg\varphi$ 沿有限语法树推进到有界矩阵。对合取析取用 De Morgan 律，对无界全称改为无界存在，对有界全称与有界存在使用
$$
\neg\forall x<\tau\,\psi \equiv \exists x<\tau\,\neg\psi,\qquad
\neg\exists x<\tau\,\psi \equiv \forall x<\tau\,\neg\psi.
$$
这些等价在经典逻辑中即使量化范围为空也成立；有界矩阵的否定仍有界。因此 $\neg\varphi$ 得到 $\mathcal C_+$ 代表。定理 117.1 将此代表规范成 $\exists\bar u\,\alpha$，其中 $\alpha$ 有界。再次否定并使用经典消去双重否定与无界量词对偶，得
$$
\varphi\equiv\neg(\exists\bar u\,\alpha)
\equiv\forall\bar u\,\neg\alpha.
$$
矩阵 $\neg\alpha$ 仍有界，故结论成立。不需独立假定负类的某种无界选择原则，所有非平凡汇集已经在正类规范化中承担。

## 117.4 从单块归纳回到闭包式归纳

**定理 117.3（语法类的归纳模式等价）。** 在第一百一十五章的离散序及四条算术加法条件下，以下四种普通归纳模式等价：
$$
I\Sigma^{\mathrm{p}}_1,\qquad I\Pi^{\mathrm{p}}_1,\qquad
I\mathcal C_+,\qquad I\mathcal C_-.
$$

**证明。** 首先所有单块存在公式本身都由 $\mathcal C_+$ 的生成操作得到，所以 $I\mathcal C_+\to I\Sigma^{\mathrm{p}}_1$。反向假定模型满足 $I\Sigma^{\mathrm{p}}_1$，由定理 116.2 模型满足全部有界矩阵汇集实例，故定理 117.1 对该模型有效。给定任一 $\mathcal C_+$ 公式，在该模型内由其等价的一块存在代表取得归纳实例；由于所有参数赋值和每个 $x$ 的真值相同，归纳实例前件与结论分别等价，因此原公式的归纳实例成立。可得到 $I\mathcal C_+$。

第二，两生成类互为否定对偶（如推论 117.2 开始的推进论证，交换两类也成立），且对有界量词、与有界矩阵合取析取封闭；第一百一十五章定理 115.2 的全部条件满足，故 $I\mathcal C_+\Longleftrightarrow I\mathcal C_-$。

第三，任一单块全称公式在 $\mathcal C_-$ 中，所以 $I\mathcal C_-\to I\Pi^{\mathrm{p}}_1$。要从 $I\Pi^{\mathrm{p}}_1$ 反向推出，不能提前调用推论 117.2，因为证明该推论所需的汇集尚未从该模式取得。我们直接使用第一百一十五章的反向传播构造。取 $\varphi(x,\bar a)=\exists\bar u\,\theta(x,\bar u,\bar a)$，假定其基步与正向步进成立但有反例 $b$，定义
$$
Q(t)=\forall x\le b\,
       (x+t=b\to\neg\varphi(x,\bar a)).
$$
因为 $\neg\varphi\equiv\forall\bar u\,\neg\theta$，将 $Q$ 等价改写为
$$
\forall\bar u\,\forall x\le b\,
       (x+t=b\to\neg\theta(x,\bar u,\bar a)).
$$
这一改写只需要普通经典全称量词换位与无关变量穿越蕴涵：$x+t=b$ 和 $x\le b$ 不含新鲜的 $\bar u$，所以可以把 $\forall\bar u$ 移到它们前面再交换全称次序。它的外层是单块无界全称，剩余矩阵有界，因此可合法地使用 $I\Pi^{\mathrm{p}}_1$ 到这个代表。按定理 115.2 的具体基步与步进推导（只使用零最小及四条加法条件），得 $Q(0)$、$\forall t(Q(t)\to Q(St))$，故 $Q(b)$，进而 $\neg\varphi(0,\bar a)$，与归纳基矛盾。于是 $\varphi$ 的归纳实例成立，从而有 $I\Pi^{\mathrm{p}}_1\to I\Sigma^{\mathrm{p}}_1$。结合前三条得到四模式等价。

最后这一步有别于粗略说「单块全称类对有界全称封闭」：在本章具体公式中我们明确写出可合法移出的量词及新矩阵。它没有先给较广的正类使用归纳而造成证明循环。通过精确匹配模式，可以把看似两个不同语法类的归纳模式联系起来，同时掌握每次等价用了哪条底公理。

## 习题

[查看本章题解](SOLUTIONS.md#第一百一十七章)

<div data-mb-exercise="ch117-ex01">

**练习 117.1。** 将 $(\exists u\,\alpha(u,a))\lor(\exists v\,\beta(v,a))$ 规范为单块存在公式，其中两个矩阵均有界。说明某个分支成立而另一个没有见证时，新式仍然成立。

</div>

<div data-mb-exercise="ch117-ex02">

**练习 117.2。** 对有界矩阵 $\eta(x,u,v)$，将 $\forall x<a\,\exists u\,\exists v\,\eta(x,u,v)$ 规范为单块存在公式，明确使用哪一项汇集实例，以及得到的矩阵为什么有界。

</div>

<div data-mb-exercise="ch117-ex03">

**练习 117.3。** 对有界矩阵 $\theta(x,y,z)$，将
$$
\exists x<a\,\forall y\,\theta(x,y,z)
$$
规范为等价的单块全称公式（在包含汇集的底理论内）。写出所需对偶、汇集和最后的否定步骤。

</div>

<div data-mb-exercise="ch117-ex04">

**练习 117.4。** 设 $\varphi(x,a)=\exists u\,\alpha(x,u,a)$，其中 $\alpha$ 有界。证明反向传播公式 $\forall x\le b\,(x+t=b\to\neg\varphi(x,a))$ 可不经汇集直接改写成单块全称公式。为何这对证明定理 117.3 的最后一个方向重要？

</div>

<div data-mb-exercise="ch117-ex05">

**练习 117.5。** 对有界 $\gamma(x,u,y,v)$，将
$$
\forall x<a\,\exists u\,\forall y<b\,\exists v\,\gamma(x,u,y,v)
$$
按定理 117.1 的递归算法得到具体单块存在公式。标出两次汇集，以及内层共同界相对于 $x,u$ 的参数依赖位置。

</div>
