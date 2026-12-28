# #h-dc636ea28cd41b35 带常元及遗忘常元的对换代数积截面

教材来源：固定 Git 修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976 的 books/universal-algebra/03_products_and_subdirect_embeddings.md 第141–149行练习3.1和 SOLUTIONS.md 第184–198行完整配对题解；固定源、独立严审树084d74a79e7e64dd80d77ee0eb3a00630ffeca20、HEAD/当前全文及配对块字节相同。

命题 #h-d716d7f431475c28（练习3.1：对换代数积的常元与全部截面）：签名恰由一元 s 和常元 c 构成，A={0,1}、B={u,v}，s 在各自交换两个元素且 c 分别取0,u。真实代数积常元为(0,u)，交换两对元素 (0,u)↔(1,v)、(0,v)↔(1,u)。所有满足第二投影复合 h 为 B 上恒等同态的实际语言 Hom h:B→A×B 中，有且仅有 h(u)=(0,u)、h(v)=(1,v)。在源、两因子和积同步遗忘常元（仅保留一元 s）后，恰有两个这样的 Hom：原先 h 与 h'(u)=(1,u), h'(v)=(0,v)。

证明：复用 @h-f02a36b4a83c390c 的真实一元/常元签名、实际 unaryStructure、常元 actualE 与 actualStep 及 @h-4ff498f8d39408ee 的真实 Bool 交换模型，令 B 是独立两元素类型 Label，交换 u 和 v，常元 u。使用 @h-eaccc62f80d3dcc0 的真实代数积结构，实际常元和一元交换运算按坐标计算恰为原文；逐两个元素与两种布尔值直接核验四个对应关系。构造真正 fullSecondProjection 与 fullSection，分别验证零元和一元符号的保运算条件，计算两个值且第二投影复合严格为真实恒等 Hom。任一带常元的语言 Hom h 都由常元保持给 h(u)=(0,u)，一元保持给 h(v)=actualStep(h(u))=(1,v)；真实 Hom 点态外延性推出 h 等于 fullSection，因而其中满足投影条件的 Hom 恰唯一。

去常元并不只是删除一个假设：建立仅有一个一元符号的实际 StepOnlyLanguage，构造真实语言包含 stepOnlyInclusion:StepOnlyLanguage→ᴸunaryLanguage，利用 Mathlib LHom.reduct 在 A、B、积上遗忘原常元，数学结构仍保留原来的一元运算。实际 reductSecondProjection 为第二投影 Hom。对两个可能的 a∈Bool 构造 true reductSection(a)，其 u 值为(a,u)，v 值为(!a,v)，逐输入证明交换保运算且投影复合是真恒等 Hom。对任一符合条件的真实 h，投影复合等式给 h(u) 的第二分量 u，第一分量记 a；由一元保持给 h(v)=actualStep(h(u))=(!a,v)。逐点 Hom 外延性证明 h 等于 reductSection(a)，再用 Bool 两分证明恰是两个候选之一。两个候选在 u 的首分量不同而实际 Hom 不同，a=false 的候选逐点与原 fullSection 一致。完整匹配原题和配对题解，尤其实际遗忘常元后的额外截面。
